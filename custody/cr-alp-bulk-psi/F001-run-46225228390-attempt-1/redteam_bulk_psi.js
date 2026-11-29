#!/usr/bin/env node
// Independent BigInt replay of the finite Euler-Maclaurin expression, with its own Bernoulli numbers.
// Usage: redteam_bulk_psi.js PI_DATA PSI_RESULTS
const assert=require("node:assert/strict"),fs=require("node:fs");
const S=10n**340n,W=10n**50n,[piPath,resPath]=process.argv.slice(2);
const pi=JSON.parse(fs.readFileSync(piPath,"utf8")).cases.Pi.endpoints.map(BigInt);
const data=JSON.parse(fs.readFileSync(resPath,"utf8"));
const floor=(n,d)=>{assert(d>0n);return n/d-(n<0n&&n%d!==0n?1n:0n)},ceil=(n,d)=>-floor(-n,d),point=n=>[n*S,n*S],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b)),min=z=>z.reduce((a,b)=>a<b?a:b),max=z=>z.reduce((a,b)=>a>b?a:b);
const mul=(a,b)=>{const z=a.flatMap(x=>b.map(y=>x*y));return [floor(min(z),S),ceil(max(z),S)]};
const div=(a,b)=>{assert(b[0]>0n);const z=a.flatMap(x=>b.map(y=>[x*S,y]));return [min(z.map(([n,d])=>floor(n,d))),max(z.map(([n,d])=>ceil(n,d)))]};
// Bernoulli numbers by the Akiyama-Tanigawa algorithm (a different recursion from the program's).
const gcd=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b]}return a},rat=(n,d)=>{const g=gcd(n,d)||1n;return d<0n?[-n/g,-d/g]:[n/g,d/g]};
const A=[],B=[];
for(let m=0;m<=180;m++){A[m]=rat(1n,BigInt(m+1));for(let k=m;k>=1;k--){const a=A[k-1],b=A[k];A[k-1]=rat(BigInt(k)*(a[0]*b[1]-b[0]*a[1]),a[1]*b[1]);}B[m]=A[0];}
assert.deepEqual(B[2],[1n,6n]);assert.deepEqual(B[12],[-691n,2730n]);
const nu0=div(pi,div(point(11n),point(5n)));
const ser=(x,alt)=>{const v=alt?neg(mul(x,x)):mul(x,x);let t=x,z=point(0n);for(let i=0;i<400;i++){z=add(z,div(t,point(BigInt(2*i+1))));t=mul(t,v);}return z;};
const logs=x=>ser(div(sub(x,point(1n)),add(x,point(1n))),false).map((e,i)=>2n*e+(i?1n:-1n));
const L2=logs(point(2n));
let count=0;
for(const [tag,r] of Object.entries(data.frequencies)){
 const j=r.j;assert.equal(tag,`J${String(j).padStart(3,"0")}`);
 const y=div(mul(point(BigInt(j)),nu0),point(2n));
 const h=[];
 for(let m=0;m<=512;m++){const x=div(point(BigInt(4*m+1)),point(4n)),d=add(mul(x,x),mul(y,y)),a=div(x,d),b=div(neg(y),d);h.push([a,b,sub(mul(a,a),mul(b,b))]);}
 const shift=div(point(2049n),point(4n)),total=add(mul(shift,shift),mul(y,y));
 let k=0,x=total;while(x[0]+x[1]>4n*S){k++;x=[floor(total[0],1n<<BigInt(k)),ceil(total[1],1n<<BigInt(k))];}
 const lr=div(add(logs(x),[BigInt(k)*L2[0],BigInt(k)*L2[1]]),point(2n));
 const w=div(y,shift),at=ser(w,true),li=[at[0]-1n,at[1]+1n];
 const [z0,z1,u0]=h[512],u1=add(mul(z0,z1),mul(z1,z0));
 let re=sub(lr,div(z0,point(2n))),im=sub(li,div(z1,point(2n))),tr=add(z0,div(u0,point(2n))),p=[u0,u1];
 for(let m=1;m<=90;m++){
  const [n,d]=B[2*m],bg=div(point(n),point(d*BigInt(2*m))),b=div(point(n),point(d));
  re=sub(re,mul(bg,p[0]));im=sub(im,mul(bg,p[1]));tr=add(tr,mul(b,sub(mul(p[0],z0),mul(p[1],z1))));
  p=[sub(mul(p[0],u0),mul(p[1],u1)),add(mul(p[0],u1),mul(p[1],u0))];
 }
 for(let m=0;m<512;m++){re=sub(re,h[m][0]);im=sub(im,h[m][1]);tr=add(tr,h[m][2]);}
 const s=a=>a.map(String);
 assert.deepEqual({z0:s(z0),z1:s(z1),u0:s(u0),u1:s(u1),lr:s(lr),li:s(li),re:s(re),im:s(im),tr:s(tr)},
  {z0:r.z0,z1:r.z1,u0:r.u0,u1:r.u1,lr:r.lr,li:r.li,re:r.re,im:r.im,tr:r.tr},tag);
 assert.deepEqual([re,im,tr].map(a=>[String(a[0]-W),String(a[1]+W)]),r.original,tag+" original");
 // Sanity only: digamma/trigamma at 1/4+iy in double precision, independently of the shift 512 method.
 const val=a=>Number(a[0]/(10n**320n))/1e20,Y=j*Math.PI/2.2/2;
 const cm=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],ci=a=>{const d=a[0]*a[0]+a[1]*a[1];return [a[0]/d,-a[1]/d]};
 let psi=[0,0],tri=[0,0];const N=40;
 for(let m=0;m<N;m++){const q=ci([0.25+m,Y]);psi=[psi[0]-q[0],psi[1]-q[1]];const q2=cm(q,q);tri=[tri[0]+q2[0],tri[1]+q2[1]];}
 const Z=[0.25+N,Y],q=ci(Z),q2=cm(q,q),q3=cm(q2,q),q4=cm(q2,q2),q5=cm(q4,q);
 psi=[psi[0]+Math.log(Math.hypot(...Z))-q[0]/2-q2[0]/12+q4[0]/120,psi[1]+Math.atan2(Z[1],Z[0])-q[1]/2-q2[1]/12+q4[1]/120];
 tri=[tri[0]+q[0]+q2[0]/2+q3[0]/6-q5[0]/30,0];
 assert(Math.abs(val(re)-psi[0])<1e-9&&Math.abs(val(im)-psi[1])<1e-9&&Math.abs(val(tr)-tri[0])<1e-9,`${tag} sanity ${val(re)} ${psi[0]} ${val(im)} ${psi[1]} ${val(tr)} ${tri[0]}`);
 count++;
}
console.log(JSON.stringify({status:"INDEPENDENT_BULK_PSI_PASS",frequencies:count,bernoulli_even_terms:90,shift_terms:512}));
