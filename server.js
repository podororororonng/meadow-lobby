"use strict";
// Global presence / room discovery. Gameplay stays on Unity Relay (no frame forwarding).
const http=require("http"),crypto=require("crypto"),{WebSocketServer}=require("ws");
const PORT=Number(process.env.PORT||8080),MAX=200,players=new Map(), watching=new Map(), pending=new Map(), ips=new Map();
const text=(v,n=32)=>typeof v==="string"?v.replace(/[\u0000-\u001f\u007f\u202a-\u202e\u2066-\u2069<>]/g,"").trim().slice(0,n):"";
const int=(v,a,b)=>Number.isFinite(v)?Math.max(a,Math.min(b,Math.floor(v))):a;
const code=v=>typeof v==="string"&&/^[A-Z0-9]{4,12}$/.test(v)?v:"";
const send=(ws,v)=>{if(ws.readyState===1&&ws.bufferedAmount<262144)try{ws.send(JSON.stringify(v))}catch{}else if(ws.bufferedAmount>=262144)ws.terminate()};
const broadcast=(v,except="")=>{for(const p of players.values())if(p.id!==except)send(p.ws,v)};
const peer=p=>({id:p.id,nickname:p.nickname,charIdx:p.charIdx,skinIdx:p.skinIdx,x:p.x,facing:p.facing,walking:p.walking,cafe:p.cafe,wins:0,losses:0,status:p.status,spectateHost:p.spectateHost,opponentName:p.opponentName});
const rooms=()=>[...players.values()].filter(p=>p.code&&Date.now()-p.lastState<8000).map(p=>({id:p.id,roomName:p.roomName,hostName:p.nickname,code:p.code,playerCount:1,maxPlayers:2}));
const publish=()=>broadcast({type:"rooms",rooms:rooms()});
const server=http.createServer((req,res)=>{
 if(req.url==="/"||req.url==="/health"||req.url==="/ping"){
  res.writeHead(200,{"Content-Type":"application/json; charset=utf-8"});
  res.end(JSON.stringify({status:"ok",protocol:"MA62",onlinePlayers:players.size,publicRooms:rooms().length}));
 }else{res.writeHead(404);res.end("Not found")}
});
const wss=new WebSocketServer({server,maxPayload:8192,perMessageDeflate:false});
wss.on("connection",(ws,req)=>{
 const ip=req.socket.remoteAddress||"unknown"; const limit=Number(process.env.MAX_PER_IP)||200;
 if((ips.get(ip)||0)>=limit){ws.close(1013);return}
 if(players.size>=MAX){send(ws,{type:"error",reason:"LOBBY_FULL"});ws.close(1013);return}
 const id=crypto.randomUUID(),p={id,ws,nickname:"Player",charIdx:0,skinIdx:0,x:0,facing:1,walking:false,cafe:false,wins:0,losses:0,code:"",roomName:"",lastState:Date.now(),lastChat:0,lastInvite:0,alive:true,lastMessage:0,burst:0,rateStart:Date.now()};
 p.status="menu";p.spectateHost=false;p.opponentName="";ips.set(ip,(ips.get(ip)||0)+1);players.set(id,p);send(ws,{type:"welcome",id,peers:[...players.values()].filter(x=>x.id!==id).map(peer),rooms:rooms(),protocol:2,onlineCount:players.size});broadcast({type:"presence_count",onlineCount:players.size});broadcast({type:"peer_state",...peer(p)},id);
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
    p.x=Number.isFinite(m.x)?Math.max(-39.5,Math.min(39.5,m.x)):0;p.facing=m.facing===-1?-1:1;p.walking=m.walking===true;
    p.status=["cafe","single","match","spectating","waiting","menu"].includes(m.status)?m.status:p.cafe?"cafe":"menu";p.opponentName=text(m.opponentName,24);if(p.spectateHost&&!(p.status==="match"&&m.spectateHost===true))endWatch(id);p.spectateHost=p.status==="match"&&m.spectateHost===true;
    p.code=code(m.code);p.roomName=p.code?(text(m.roomName,28)||p.nickname+" room"):"";
    broadcast({type:"peer_state",...peer(p)},id);
    if(old!==p.code+"|"+p.roomName+"|"+p.nickname)publish();break;
   }
   case "chat":{
    const message=text(m.text,120);if(!message||now-p.lastChat<600)return;p.lastChat=now;
    broadcast({type:"chat",id,nickname:p.nickname,text:message,status:p.status});break;
   }
   case "whisper":{const q=players.get(m.target),message=text(m.text,120);if(!q||q===p||!message||now-p.lastChat<600)break;p.lastChat=now;const packet={type:"whisper",id,target:q.id,nickname:p.nickname,targetName:q.nickname,text:message,status:p.status};send(ws,packet);send(q.ws,packet);break;}
   case "spectate_join":{let q=players.get(m.target);if(q&&!q.spectateHost){const matches=[...players.values()].filter(h=>h.spectateHost&&h.nickname===q.opponentName&&h.opponentName===q.nickname);q=matches.length===1?matches[0]:null}if(!q||q===p||!q.spectateHost||watchCount(q.id)>=4||now-p.lastInvite<3000){send(ws,{type:"spectate_end"});break}p.lastInvite=now;leaveWatch(id);watching.set(id,q.id);notify(q.id);break;}
   case "spectate_leave":leaveWatch(id);break;
   case "spectate_state":{if(!p.spectateHost||now-(p.lastSnapshot||0)<50||!m.snapshot||typeof m.snapshot!=="object"||Array.isArray(m.snapshot))break;p.lastSnapshot=now;const snapshot=Object.create(null);for(const [k,v] of Object.entries(m.snapshot)){if(k.length>32)continue;if(typeof v==="number"&&Number.isFinite(v))snapshot[k]=Math.max(-100000,Math.min(100000,v));else if(typeof v==="string")snapshot[k]=text(v,64);else if(typeof v==="boolean")snapshot[k]=v;}for(const [viewer,host] of watching)if(host===id&&players.has(viewer))send(players.get(viewer).ws,{type:"spectate_state",id,snapshot});break;}
   case "duel_invite":{
    const q=players.get(m.target),c=code(m.code);
    if(!q||q===p||["match","spectating","waiting"].includes(q.status)||!c||now-p.lastInvite<3000){send(ws,{type:"error",reason:"대전 신청 불가"});return}
    p.lastInvite=now;pending.set(id+"|"+q.id,now+18000);send(q.ws,{type:"duel_invite",id,nickname:p.nickname,code:c});send(ws,{type:"duel_sent",target:q.id});break;
   }
   case "duel_decline":{
    if(now-p.lastInvite<1000)return;p.lastInvite=now;
    const q=players.get(m.target);if(q&&q!==p&&pending.get(q.id+"|"+id)>now){pending.delete(q.id+"|"+id);send(q.ws,{type:"duel_decline",id,nickname:p.nickname});}break;
   }
  }
 });
 const close=()=>{if(!players.delete(id))return;leaveWatch(id);endWatch(id);for(const k of pending.keys())if(k.split("|").includes(id))pending.delete(k);if(ips.get(ip)<=1)ips.delete(ip);else ips.set(ip,ips.get(ip)-1);broadcast({type:"presence_count",onlineCount:players.size});broadcast({type:"peer_left",id});publish()};
 ws.on("close",close);ws.on("error",()=>{try{ws.terminate()}catch{}});
});
const watchCount=id=>[...watching.values()].filter(h=>h===id).length;
const notify=id=>{const p=players.get(id);if(p)send(p.ws,{type:"spectate_count",count:watchCount(id)})};
const leaveWatch=id=>{const h=watching.get(id);watching.delete(id);if(h)notify(h)};
const endWatch=id=>{for(const [v,h] of watching)if(h===id){watching.delete(v);if(players.has(v))send(players.get(v).ws,{type:"spectate_end"})}notify(id)};
const heartbeat=setInterval(()=>{for(const [k,v] of pending)if(v<Date.now())pending.delete(k);
 for(const p of players.values()){
  if(!p.alive){p.ws.terminate();continue}
  p.alive=false;try{p.ws.ping()}catch{}
  if(p.code&&Date.now()-p.lastState>8000){p.code="";p.roomName="";publish()}
 }
},10000);heartbeat.unref();
server.listen(PORT,"0.0.0.0",()=>console.log("MeadowArena MA62 lobby listening",PORT));
