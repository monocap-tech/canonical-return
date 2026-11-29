#!/usr/bin/env node
// Independent BigInt replay of the 85 shifted arctangents, with inward endpoint mutations.
// Usage: redteam_bulk_atan.js PI_DATA ATAN_RESULTS
const assert=require("node:assert/strict"),fs=require("node:fs");
const S=10n**340n,[piPath,resPath]=process.argv.slice(2);
const pi=JSON.parse(fs.readFileSync(piPath,"utf8")).cases.Pi.endpoints.map(BigInt);
const data=JSON.parse(fs.readFileSync(resPath,"utf8"));
const floor=(n,d)=>{assert(d>0n);return n/d-(n<0n&&n%d!==0n?1n:0n)},ceil=(n,d)=>-floor(-n,d),point=n=>[n*S,n*S],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],min=z=>z.reduce((a,b)=>a<b?a:b),max=z=>z.reduce((a,b)=>a>b?a:b);
const mul=(a,b)=>{const z=a.flatMap(x=>b.map(y=>x*y));return [floor(min(z),S),ceil(max(z),S)]};
const div=(a,b)=>{assert(b[0]>0n);const z=a.flatMap(x=>b.map(y=>[x*S,y]));return [min(z.map(([n,d])=>floor(n,d))),max(z.map(([n,d])=>ceil(n,d)))]};
const mok=(a,b,c)=>a.every(x=>b.every(y=>c[0]*S<=x*y&&x*y<=c[1]*S)),dok=(a,b,c)=>b.every(y=>y>0n)&&a.every(x=>b.every(y=>c[0]*y<=x*S&&x*S<=c[1]*y));
let ops=0,mutations=0;const check=(f,a,b,c)=>{assert(f(a,b,c));assert(!f(a,b,[c[0]+1n,c[1]]));assert(!f(a,b,[c[0],c[1]-1n]));ops++;mutations+=2};
// A quotient or product that lands exactly on the grid still rejects an inward move, so every step is mutated.
const M=(a,b)=>{const c=mul(a,b);check(mok,a,b,c);return c},D=(a,b)=>{const c=div(a,b);check(dok,a,b,c);return c};
const nu0=div(pi,div(point(11n),point(5n))),shift=div(point(2049n),point(4n));
let count=0;
for(let j=1;j<=85;j++){
 const w=D(D(M(point(BigInt(j)),nu0),point(2n)),shift),v=neg(M(w,w));
 assert(w[0]>0n&&3n*w[1]<=S);
 let t=w,z=[0n,0n];
 for(let i=0;i<400;i++){z=add(z,D(t,point(BigInt(2*i+1))));t=M(t,v);}
 const out=[z[0]-1n,z[1]+1n];
 // Sanity only: compare with double precision.
 const val=x=>Number(x/(10n**320n))/1e20,ref=Math.atan(j*Math.PI/2.2/2/512.25);
 assert(Math.abs(val(out[0])-ref)<1e-12&&Math.abs(val(out[1])-ref)<1e-12,`${j} sanity`);
 assert.deepEqual(data.frequencies[`J${String(j).padStart(3,"0")}`],{j,w:w.map(String),v:v.map(String),Atan:out.map(String)},`J${j}`);count++;
}
assert.equal(Object.keys(data.frequencies).length,count);
console.log(JSON.stringify({status:"INDEPENDENT_BULK_ATAN_PASS",frequencies:count,ops,mutations}));
