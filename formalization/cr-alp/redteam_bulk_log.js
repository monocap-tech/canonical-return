#!/usr/bin/env node
// Independent BigInt replay of the 85 shifted logarithms, with inward endpoint mutations.
// Usage: redteam_bulk_log.js PI_DATA LOG_RESULTS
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
const nu0=div(pi,div(point(11n),point(5n))),shift=div(point(2049n),point(4n)),xsq=mul(shift,shift);
// log 2 recomputed here from its own series, not read from the repository.
const series=(x,check_)=>{const m=check_?M:mul,d=check_?D:div,u=d(add(x,neg(point(1n))),add(x,point(1n))),v=m(u,u);let t=u,z=[0n,0n];
 for(let i=0;i<400;i++){z=add(z,d(t,point(BigInt(2*i+1))));t=m(t,v);}return {u,v,out:[2n*z[0]-1n,2n*z[1]+1n]};};
const log2=series(point(2n),false).out;
let count=0;
for(let j=1;j<=85;j++){
 const half=D(M(point(BigInt(j)),nu0),point(2n)),total=add(xsq,M(half,half));
 let k=0,x=total;while(x[0]+x[1]>4n*S){k++;x=[floor(total[0],1n<<BigInt(k)),ceil(total[1],1n<<BigInt(k))];}
 const red=D(total,point(1n<<BigInt(k))),s=series(red,true);
 assert(red[0]===x[0]&&red[1]===x[1]&&s.u[0]>0n&&20n*s.u[1]<7n*S);
 const full=add(s.out,[BigInt(k)*log2[0],BigInt(k)*log2[1]]),out=D(full,point(2n));
 // Sanity only: compare with double precision.
 const val=x=>Number(x/(10n**320n))/1e20,y=j*Math.PI/2.2/2,ref=Math.log(512.25*512.25+y*y)/2;
 assert(Math.abs(val(out[0])-ref)<1e-12&&Math.abs(val(out[1])-ref)<1e-12,`${j} sanity`);
 assert.deepEqual(data.frequencies[`J${String(j).padStart(3,"0")}`],{j,k,u:s.u.map(String),v:s.v.map(String),Series:s.out.map(String),Full:full.map(String),Log:out.map(String)},`J${j}`);count++;
}
assert.equal(Object.keys(data.frequencies).length,count);
console.log(JSON.stringify({status:"INDEPENDENT_BULK_LOG_PASS",frequencies:count,ops,mutations}));
