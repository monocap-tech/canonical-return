#!/usr/bin/env node
// Independent BigInt replay of the negative reduced-argument pilot, with endpoint mutations.
const assert=require("node:assert/strict"),fs=require("node:fs");
const S=10n**340n;
const pi=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).cases.Pi.endpoints.map(BigInt);
const logs=JSON.parse(fs.readFileSync(process.argv[3],"utf8")).cases;
const floor=(n,d)=>{assert(d>0n);return n/d-(n<0n&&n%d!==0n?1n:0n)},ceil=(n,d)=>-floor(-n,d),point=n=>[n*S,n*S],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],min=z=>z.reduce((a,b)=>a<b?a:b),max=z=>z.reduce((a,b)=>a>b?a:b);
const mul=(a,b)=>{const z=a.flatMap(x=>b.map(y=>x*y));return [floor(min(z),S),ceil(max(z),S)]};
const div=(a,b)=>{assert(b[0]>0n);const z=a.flatMap(x=>b.map(y=>[x*S,y]));return [min(z.map(([n,d])=>floor(n,d))),max(z.map(([n,d])=>ceil(n,d)))]};
const mok=(a,b,c)=>a.every(x=>b.every(y=>c[0]*S<=x*y&&x*y<=c[1]*S)),dok=(a,b,c)=>b.every(y=>y>0n)&&a.every(x=>b.every(y=>c[0]*y<=x*S&&x*S<=c[1]*y));
let ops=0,mutations=0;const check=(f,a,b,c)=>{assert(f(a,b,c));assert(!f(a,b,[c[0]+1n,c[1]]));assert(!f(a,b,[c[0],c[1]-1n]));ops++;mutations+=2};
const M=(a,b)=>{const c=mul(a,b);check(mok,a,b,c);return c},D=(a,b)=>{const c=div(a,b);check(dok,a,b,c);return c};
const end=a=>a.map(String);
const collar=D(point(11n),point(5n)),nu0=D(pi,collar),two=mul(point(2n),pi),pairs={};
for(const [j,n] of [[18,8],[73,4]]){
 const lg=logs[String(n)].endpoints.map(BigInt),nu=M(point(BigInt(j)),nu0),arg=M(nu,lg);
 const num=arg[0]+arg[1],den=two[0]+two[1];let period=num/den;const rem=num%den;if(2n*rem>den||2n*rem===den&&period%2n!==0n)period++;
 const periodic=M(point(2n*period),pi),reduced=add(arg,neg(periodic)),q=neg(M(reduced,reduced));
 assert(reduced[1]<0n&&reduced[0]>-4n*S);
 const traces={};
 for(const [name,e,init] of [["Sin",1,reduced],["Cos",0,point(1n)]]){
  let t=init,z=t;const ts=[end(t)],ms=[];
  for(let i=0;i<399;i++){const m=M(t,q);ms.push(end(m));t=D(m,point(BigInt((2*i+e+1)*(2*i+e+2))));z=add(z,t);ts.push(end(t));}
  const out=[z[0]-1n,z[1]+1n];
  // Cross-check the enclosure against double precision (sanity only).
  const val=x=>Number(x/(10n**320n))/1e20,ref=Math[name.toLowerCase()](val(reduced[0]));
  assert(Math.abs(val(out[0])-ref)<1e-12&&Math.abs(val(out[1])-ref)<1e-12,name+" sanity");
  traces[name]={t:ts,mid:ms,out:end(out),width:String(out[1]-out[0])};
 }
 pairs[`P${j}N${n}`]={j,n,period:Number(period),log:end(lg),nu:end(nu),arg:end(arg),periodic:end(periodic),reduced:end(reduced),q:end(q),traces};
}
const data={scale:String(S),pi:end(pi),collar:end(collar),nu0:end(nu0),pairs};
let matched=false;
if(process.argv[4]){const a=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));for(const [k,v] of Object.entries(data))assert.deepEqual(a[k],v,k);matched=true}
console.log(JSON.stringify({status:"INDEPENDENT_SIGNED_NEG_PILOT_PASS",ops,mutations,matched,...data},null,2));
