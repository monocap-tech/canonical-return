#!/usr/bin/env node
// Independent BigInt replay of a bulk batch, with inward endpoint mutations.
// Usage: redteam_bulk_trig.js PI_DATA LOG_DATA BATCH_RESULTS JLO JHI
const assert=require("node:assert/strict"),fs=require("node:fs");
const S=10n**340n,[piPath,logPath,resPath,jlo,jhi]=process.argv.slice(2);
const pi=JSON.parse(fs.readFileSync(piPath,"utf8")).cases.Pi.endpoints.map(BigInt);
const logs=JSON.parse(fs.readFileSync(logPath,"utf8")).cases;
const data=JSON.parse(fs.readFileSync(resPath,"utf8"));
const floor=(n,d)=>{assert(d>0n);return n/d-(n<0n&&n%d!==0n?1n:0n)},ceil=(n,d)=>-floor(-n,d),point=n=>[n*S,n*S],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],min=z=>z.reduce((a,b)=>a<b?a:b),max=z=>z.reduce((a,b)=>a>b?a:b);
const mul=(a,b)=>{const z=a.flatMap(x=>b.map(y=>x*y));return [floor(min(z),S),ceil(max(z),S)]};
const div=(a,b)=>{assert(b[0]>0n);const z=a.flatMap(x=>b.map(y=>[x*S,y]));return [min(z.map(([n,d])=>floor(n,d))),max(z.map(([n,d])=>ceil(n,d)))]};
const mok=(a,b,c)=>a.every(x=>b.every(y=>c[0]*S<=x*y&&x*y<=c[1]*S)),dok=(a,b,c)=>b.every(y=>y>0n)&&a.every(x=>b.every(y=>c[0]*y<=x*S&&x*S<=c[1]*y));
let ops=0,mutations=0;const check=(f,a,b,c)=>{assert(f(a,b,c));assert(!f(a,b,[c[0]+1n,c[1]]));assert(!f(a,b,[c[0],c[1]-1n]));ops++;mutations+=2};
const M=(a,b)=>{const c=mul(a,b);check(mok,a,b,c);return c},D=(a,b)=>{const c=div(a,b);check(dok,a,b,c);return c};
const end=a=>a.map(String),nu0=div(pi,div(point(11n),point(5n))),two=mul(point(2n),pi);
let count=0;
for(let j=Number(jlo);j<=Number(jhi);j++)for(const n of [2,3,4,5,7,8,9]){
 const lg=logs[String(n)].endpoints.map(BigInt),arg=M(M(point(BigInt(j)),nu0),lg);
 const num=arg[0]+arg[1],den=two[0]+two[1];let p=num/den;const rem=num%den;if(2n*rem>den||2n*rem===den&&p%2n!==0n)p++;
 const reduced=add(arg,neg(M(point(2n*p),pi))),q=neg(M(reduced,reduced));
 assert((reduced[1]<0n||reduced[0]>0n)&&reduced[0]>-4n*S&&reduced[1]<4n*S);
 const rec={j,n,period:Number(p),reduced:end(reduced),q:end(q)};
 for(const [name,e,init] of [["Sin",1,reduced],["Cos",0,point(1n)]]){
  let t=init,z=t;
  for(let i=0;i<399;i++){t=D(M(t,q),point(BigInt((2*i+e+1)*(2*i+e+2))));z=add(z,t);}
  const out=[z[0]-1n,z[1]+1n];
  // Sanity only: compare with double precision.
  const val=x=>Number(x/(10n**320n))/1e20,x=j*Math.PI/2.2*Math.log(n),ref=Math[name.toLowerCase()](x);
  assert(Math.abs(val(out[0])-ref)<1e-9&&Math.abs(val(out[1])-ref)<1e-9,`${name} ${j} ${n} sanity`);
  rec[name]=end(out);
 }
 assert.deepEqual(data.pairs[`J${String(j).padStart(3,"0")}N${n}`],rec,`J${j}N${n}`);count++;
}
assert.equal(Object.keys(data.pairs).length,count);
console.log(JSON.stringify({status:"INDEPENDENT_BULK_TRIG_PASS",pairs:count,ops,mutations}));
