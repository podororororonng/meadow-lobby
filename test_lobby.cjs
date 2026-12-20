const {spawn}=require('child_process');const assert=require('node:assert/strict');
const path=require('path');
const port=18766,server=path.join(__dirname,'server.js'); const WebSocket=require('ws');
const child=spawn(process.execPath,[server],{env:{...process.env,PORT:String(port)},stdio:['ignore','pipe','pipe']});child.stderr.on('data',b=>process.stderr.write(b));
const sleep=ms=>new Promise(r=>setTimeout(r,ms));
async function until(fn,ms=4000){const deadline=Date.now()+ms;while(Date.now()<deadline){let v=fn();if(v)return v;await sleep(15)}throw Error('Timed out')}
async function client(){const ws=new WebSocket('ws://127.0.0.1:'+port);let messages=[];ws.addEventListener('message',e=>messages.push(JSON.parse(String(e.data))));const welcome=await until(()=>messages.find(x=>x.type==='welcome'));return {ws,id:welcome.id,messages,send:m=>ws.send(JSON.stringify(m)),await:fn=>until(()=>messages.find(fn))}}
(async()=>{
 await until(()=>child.pid);await sleep(350);
 const A=await client(),B=await client(),C=await client();
 const state=(nick,x,extra={})=>({type:'state',nickname:nick,x,cafe:true,charIdx:2,skinIdx:3,facing:1,walking:true,wins:4,losses:2,...extra});
 A.send(state('포도',3.5));B.send(state('킨드레드',-2));C.send(state('스몰더',0));
 assert.equal((await B.await(m=>m.type==='peer_state'&&m.id===A.id)).x,3.5);console.log('PASS shared movement / Korean nickname');
 A.send({type:'chat',text:'안녕하세요!'});assert.equal((await B.await(m=>m.type==='chat'&&m.id===A.id)).text,'안녕하세요!');console.log('PASS global chat');
 await sleep(100);A.send(state('포도',4,{code:'TEST12',roomName:'공개 대전방'}));
 assert((await B.await(m=>m.type==='rooms'&&m.rooms.some(r=>r.code==='TEST12'))).rooms[0].roomName==='공개 대전방');console.log('PASS public room publish to other client');
 await sleep(100);A.send(state('포도',4));await B.await(m=>m.type==='rooms'&&m.rooms.length===0&&B.messages.indexOf(m)>B.messages.findIndex(o=>o.type==='rooms'&&o.rooms.some(r=>r.code==='TEST12')));console.log('PASS room withdrawn');
 A.send({type:'duel_invite',target:B.id,code:'PRIV12'});assert.equal((await B.await(m=>m.type==='duel_invite')).code,'PRIV12');assert(!C.messages.some(m=>m.type==='duel_invite'));console.log('PASS private invite target isolation');
 await sleep(100);A.send(state('포도',4,{cafe:false}));await B.await(m=>m.type==='peer_state'&&m.id===A.id&&!m.cafe);console.log('PASS leave cafe visibility');
 A.ws.close();await B.await(m=>m.type==='peer_left'&&m.id===A.id);console.log('PASS disconnect cleanup');
 const health=await(await fetch('http://127.0.0.1:'+port+'/health')).json();assert.equal(health.protocol,'MA62');assert.equal(health.onlinePlayers,2);console.log('PASS health');
 B.ws.close();C.ws.close();
})().catch(e=>{console.error(e);process.exitCode=1}).finally(()=>child.kill());
