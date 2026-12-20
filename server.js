"use strict";
// Global presence / room discovery. Gameplay stays on Unity Relay (no frame forwarding).
const http=require("http"),crypto=require("crypto"),{WebSocketServer}=require("ws");
const PORT=Number(process.env.PORT||8080),MAX=200,players=new Map();
const text=(v,n=32)=>typeof v==="string"?v.replace(/[\u0000-\u001f\u007f]/g,"").trim().slice(0,n):"";
const int=(v,a,b)=>Number.isFinite(v)?Math.max(a,Math.min(b,Math.floor(v))):a;
const code=v=>typeof v==="string"&&/^[A-Z0-9]{4,12}$/.test(v)?v:"";
const send=(ws,v)=>{if(ws.readyState===1&&ws.bufferedAmount<262144)try{ws.send(JSON.stringify(v))}catch{}};
const broadcast=(v,except="")=>{for(const p of players.values())if(p.id!==except)send(p.ws,v)};
const peer=p=>({id:p.id,nickname:p.nickname,charIdx:p.charIdx,skinIdx:p.skinIdx,x:p.x,facing:p.facing,walking:p.walking,cafe:p.cafe,wins:p.wins,losses:p.losses});
const rooms=()=>[...players.values()].filter(p=>p.code&&Date.now()-p.lastState<8000).map(p=>({id:p.id,roomName:p.roomName,hostName:p.nickname,code:p.code,playerCount:1,maxPlayers:2}));
const publish=()=>broadcast({type:"rooms",rooms:rooms()});
const server=http.createServer((req,res)=>{
 if(req.url==="/"||req.url==="/health"||req.url==="/ping"){
  res.writeHead(200,{"Content-Type":"application/json; charset=utf-8"});
  res.end(JSON.stringify({status:"ok",protocol:"MA62",onlinePlayers:players.size,publicRooms:rooms().length}));
 }else{res.writeHead(404);res.end("Not found")}
});
const wss=new WebSocketServer({server,maxPayload:8192,perMessageDeflate:false});
wss.on("connection",ws=>{
 if(players.size>=MAX){send(ws,{type:"error",reason:"LOBBY_FULL"});ws.close(1013);return}
 const id=crypto.randomUUID(),p={id,ws,nickname:"Player",charIdx:0,skinIdx:0,x:0,facing:1,walking:false,cafe:false,wins:0,losses:0,code:"",roomName:"",lastState:Date.now(),lastChat:0,lastInvite:0,alive:true,lastMessage:0,burst:0,rateStart:Date.now()};
 players.set(id,p);send(ws,{type:"welcome",id,peers:[...players.values()].filter(x=>x.id!==id&&x.cafe).map(peer),rooms:rooms()});
 ws.on("pong",()=>p.alive=true);
 ws.on("message",(raw,binary)=>{
  if(binary)return;
  const now=Date.now();if(now-p.rateStart>=1000){p.rateStart=now;p.burst=0}
  if(++p.burst>35){if(p.burst>90)ws.close(1008,"rate");return}
  let m;try{m=JSON.parse(raw.toString("utf8"))}catch{return}
  if(!m||typeof m!=="object")return;
  switch(m.type){
   case "ping":send(ws,{type:"pong",t:Number.isFinite(m.t)?m.t:now});break;
   case "rooms":send(ws,{type:"rooms",rooms:rooms()});break;
   case "state":{
    if(now-p.lastMessage<70)return;p.lastMessage=now;p.lastState=now;
    const old=p.code+"|"+p.roomName+"|"+p.nickname;
    p.nickname=text(m.nickname,20)||"Player";p.cafe=m.cafe===true;p.charIdx=int(m.charIdx,0,5);p.skinIdx=int(m.skinIdx,0,7);
    p.x=Number.isFinite(m.x)?Math.max(-20,Math.min(20,m.x)):0;p.facing=m.facing===-1?-1:1;p.walking=m.walking===true;
    p.wins=int(m.wins,0,999999);p.losses=int(m.losses,0,999999);
    p.code=code(m.code);p.roomName=p.code?(text(m.roomName,28)||p.nickname+" room"):"";
    broadcast({type:"peer_state",...peer(p)},id);
    if(old!==p.code+"|"+p.roomName+"|"+p.nickname)publish();break;
   }
   case "chat":{
    const message=text(m.text,120);if(!p.cafe||!message||now-p.lastChat<600)return;p.lastChat=now;
    for(const q of players.values())if(q.cafe)send(q.ws,{type:"chat",id,nickname:p.nickname,text:message});break;
   }
   case "duel_invite":{
    const q=players.get(m.target),c=code(m.code);
    if(!q||q===p||!q.cafe||!p.cafe||!c||now-p.lastInvite<3000){send(ws,{type:"error",reason:"대전 신청 불가"});return}
    p.lastInvite=now;send(q.ws,{type:"duel_invite",id,nickname:p.nickname,code:c});break;
   }
   case "duel_decline":{
    if(now-p.lastInvite<1000)return;p.lastInvite=now;
    const q=players.get(m.target);if(q&&q!==p)send(q.ws,{type:"duel_decline",id,nickname:p.nickname});break;
   }
  }
 });
 const close=()=>{if(!players.delete(id))return;broadcast({type:"peer_left",id});publish()};
 ws.on("close",close);ws.on("error",()=>{try{ws.terminate()}catch{}});
});
const heartbeat=setInterval(()=>{
 for(const p of players.values()){
  if(!p.alive){p.ws.terminate();continue}
  p.alive=false;try{p.ws.ping()}catch{}
  if(p.code&&Date.now()-p.lastState>8000){p.code="";p.roomName="";publish()}
 }
},10000);heartbeat.unref();
server.listen(PORT,"0.0.0.0",()=>console.log("MeadowArena MA62 lobby listening",PORT));
