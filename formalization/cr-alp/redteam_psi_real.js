#!/usr/bin/env node
// Independent BigInt replay of the four real-argument expressions and of the Bernoulli table.
// Usage: redteam_psi_real.js PSI_REAL_RESULTS
const assert=require("node:assert/strict"),fs=require("node:fs");
const S=10n**340n,W=10n**50n,data=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const floor=(n,d)=>{assert(d>0n);return n/d-(n<0n&&n%d!==0n?1n:0n)},ceil=(n,d)=>-floor(-n,d),point=n=>[n*S,n*S],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b)),min=z=>z.reduce((a,b)=>a<b?a:b),max=z=>z.reduce((a,b)=>a>b?a:b);
const mul=(a,b)=>{const z=a.flatMap(x=>b.map(y=>x*y));return [floor(min(z),S),ceil(max(z),S)]};
const div=(a,b)=>{assert(b[0]>0n);const z=a.flatMap(x=>b.map(y=>[x*S,y]));return [min(z.map(([n,d])=>floor(n,d))),max(z.map(([n,d])=>ceil(n,d)))]};
// Bernoulli numbers by Akiyama-Tanigawa; that gives B_1=+1/2, flipped to the B_1=-1/2 convention used here.
const gcd=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b]}return a},rat=(n,d)=>{const g=gcd(n,d)||1n;return d<0n?[-n/g,-d/g]:[n/g,d/g]};
const A=[],B=[];
for(let m=0;m<=180;m++){A[m]=rat(1n,BigInt(m+1));for(let k=m;k>=1;k--){const a=A[k-1],b=A[k];A[k-1]=rat(BigInt(k)*(a[0]*b[1]-b[0]*a[1]),a[1]*b[1]);}B[m]=A[0];}
assert.deepEqual(B[1],[1n,2n]);B[1]=[-1n,2n];
const D=BigInt(data.D);assert.equal(data.table.length,181);
data.table.forEach((t,k)=>assert.equal(BigInt(t)*B[k][1],B[k][0]*D,"table "+k));
const ser=x=>{const u=div(sub(x,point(1n)),add(x,point(1n))),v=mul(u,u);let t=u,z=point(0n);for(let i=0;i<400;i++){z=add(z,div(t,point(BigInt(2*i+1))));t=mul(t,v);}return [2n*z[0]-1n,2n*z[1]+1n];};
const L2=ser(point(2n));
const val=a=>Number(a[0]/(10n**320n))/1e20;
let count=0;
for(const [tag,r] of Object.entries(data.arguments)){
 const a=BigInt(r.a),h=[];
 for(let m=0;m<=512;m++){const x=div(point(a+4n*BigInt(m)),point(4n));h.push(div(x,mul(x,x)));}
 const sx=div(point(a+2048n),point(4n)),total=mul(sx,sx);
 let k=0,x=total;while(x[0]+x[1]>4n*S){k++;x=[floor(total[0],1n<<BigInt(k)),ceil(total[1],1n<<BigInt(k))];}
 const lr=div(add(ser(x),[BigInt(k)*L2[0],BigInt(k)*L2[1]]),point(2n));
 const z0=h[512],u0=mul(z0,z0);let p=u0,re=sub(lr,div(z0,point(2n)));
 for(let m=1;m<=90;m++){const [n,d]=B[2*m];re=sub(re,mul(div(point(n),point(d*BigInt(2*m))),p));p=mul(p,u0);}
 for(let m=0;m<512;m++)re=sub(re,h[m]);
 const s=q=>q.map(String);
 assert.deepEqual({total:s(total),lr:s(lr),z0:s(z0),u0:s(u0),re:s(re),k},{total:r.total,lr:r.lr,z0:r.z0,u0:r.u0,re:r.re,k:r.k},tag);
 assert.deepEqual([String(re[0]-W),String(re[1]+W)],r.original,tag+" original");
 // Sanity: known closed forms of digamma.
 const g=0.5772156649015329,known={1:-g-Math.PI/2-3*Math.LN2,4:-g,5:-g-Math.PI/2-3*Math.LN2+4,6:-g-2*Math.LN2+2}[r.a];
 assert(Math.abs(val(re)-known)<1e-12,`${tag} sanity ${val(re)} ${known}`);count++;
}
assert.equal(count,4);
console.log(JSON.stringify({status:"INDEPENDENT_PSI_REAL_PASS",arguments:count,table:data.table.length}));
