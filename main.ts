import{mkdirSync as MD,readdirSync as RD,readFileSync as RF,statSync as ST,writeFileSync as WF}from'node:fs';
import{join as JN}from'node:path';
const IA=Int8Array,UA=Uint8Array,NA=Int32Array,FA=Float64Array;
const Y=n=>new UA(n).fill(1);
function S(a,b){return{e:new NA(a+1),f:new NA(a+1),g:new UA((b+1)*(a+1)),h:new UA((b+1)*(a+2)),i:new UA(a),j:new NA(a+1)}}
function T(a,b){return{a:new FA(a),b:new FA(a+1),c:new NA(a+1),d:new FA((b+1)*(a+1)),e:new FA((b+1)*(a+2)),f:new FA(a+1),g:new FA(a+2)}}
function U(a){return{a:new IA(a),b:new IA(a),c:new IA(a),d:new IA(a),e:new FA(a),f:new FA(a)}}
function A(l,c,s){let le=l.length,k=c.length,a=le+1,b=le+2;
for(let i=0;i<le;i++){s.e[i+1]=s.e[i]+(l[i]==2?1:0);s.f[i+1]=s.f[i]+(l[i]==1?1:0)}
let n=(x,y)=>s.e[y]-s.e[x]==0,m=(x,y)=>s.f[y]-s.f[x]==0;
for(let j=1;j<=k;j++)s.g[j*a]=0;
for(let j=0;j<k;j++)s.h[j*b+le]=0;
for(let i=0;i<=le;i++)s.g[i]=m(0,i)?1:0;
for(let j=1;j<=k;j++){let q=c[j-1],u=j*a,v=(j-1)*a;
for(let i=1;i<=le;i++){let o=s.g[u+i-1]==1&&l[i-1]!=1,t=i-q;
if(!o&&t>=0&&n(t,i))o=j==1?s.g[t]==1:t>=1&&l[t-1]!=1&&s.g[v+t-1]==1;
s.g[u+i]=o?1:0}}
if(s.g[k*a+le]!=1)return false;
for(let i=0;i<=le;i++)s.h[k*b+i]=m(i,le)?1:0;
for(let j=k-1;j>=0;j--){let q=c[j],u=j*b,x=(j+1)*b;
for(let i=le-1;i>=0;i--){let o=l[i]!=1&&s.h[u+i+1]==1,e=i+q;
if(!o&&e<=le&&n(i,e))o=j==k-1?s.h[k*b+e]==1:e<le&&l[e]!=1&&s.h[x+e+1]==1;
s.h[u+i]=o?1:0}}
return true}
function B(l,c,o,s){let le=l.length,k=c.length;
if(!A(l,c,s))return false;
let a=le+1,b=le+2;
for(let d=0;d<le;d++){s.i[d]=0;
if(l[d]==1)continue;
for(let j=0;j<=k;j++)if(s.g[j*a+d]==1&&s.h[j*b+d+1]==1){s.i[d]=1;break}}
for(let i=0;i<=le;i++)s.j[i]=0;
for(let j=0;j<k;j++){let q=c[j];
for(let t=0;t+q<=le;t++){let e=t+q;
if(s.e[e]-s.e[t]!=0)continue;
let u=j==0?s.g[t]==1:t>=1&&l[t-1]!=1&&s.g[j*a+t-1]==1;
if(!u)continue;
let v=j==k-1?s.h[k*b+e]==1:e<le&&l[e]!=1&&s.h[(j+1)*b+e+1]==1;
if(!v)continue;
s.j[t]++;s.j[e]--}}
let r=0;
for(let d=0;d<le;d++){r+=s.j[d];
let f=r>0,e=s.i[d]==1;
if(!f&&!e)return false;
o[d]=f&&e?0:f?1:2}
return true}
function C(l,c){let j=0,r=0;
for(let i=0;i<l.length;i++){if(l[i]==1)r++;else if(r>0){if(j>=c.length||c[j]!=r)return false;j++;r=0}}
if(r>0){if(j>=c.length||c[j]!=r)return false;j++}
return j==c.length}
function D(z,g,st,rd,cd,es,bf){let w=z.w,h=z.h;
for(let m=true;m;){m=false;
for(let y=0;y<h;y++){if(!rd[y])continue;rd[y]=0;
let u=0;
for(let x=0;x<w;x++){bf.a[x]=g[y*w+x];if(bf.a[x]==0)u++}
if(u==0){if(!C(bf.a.subarray(0,w),z.r[y]))return 2;continue}
if(++st.w>st.l)return 3;
if(!B(bf.a.subarray(0,w),z.r[y],bf.b.subarray(0,w),es))return 2;
for(let x=0;x<w;x++)if(bf.b[x]!=bf.a[x]){g[y*w+x]=bf.b[x];cd[x]=1;m=true}}
for(let x=0;x<w;x++){if(!cd[x])continue;cd[x]=0;
let u=0;
for(let y=0;y<h;y++){bf.c[y]=g[y*w+x];if(bf.c[y]==0)u++}
if(u==0){if(!C(bf.c.subarray(0,h),z.c[x]))return 2;continue}
if(++st.w>st.l)return 3;
if(!B(bf.c.subarray(0,h),z.c[x],bf.d.subarray(0,h),es))return 2;
for(let y=0;y<h;y++)if(bf.d[y]!=bf.c[y]){g[y*w+x]=bf.d[y];rd[y]=1;m=true}}}
for(let i=0;i<g.length;i++)if(g[i]==0)return 1;
return E(z,g,bf)?0:2}
function E(z,g,bf){
for(let y=0;y<z.h;y++){for(let x=0;x<z.w;x++)bf.a[x]=g[y*z.w+x];if(!C(bf.a.subarray(0,z.w),z.r[y]))return false}
for(let x=0;x<z.w;x++){for(let y=0;y<z.h;y++)bf.c[y]=g[y*z.w+x];if(!C(bf.c.subarray(0,z.h),z.c[x]))return false}
return true}
function F(p,le,c,o,t){let k=c.length;
if(k==0){o.fill(0,0,le);return true}
let a=t.a,b=t.b,cc=t.c,d=t.d,e=t.e,tf=t.f,tg=t.g;
let pr=1,zc=0;
b[0]=1;cc[0]=0;
for(let i=0;i<le;i++){a[i]=1-p[i];
if(p[i]==0){zc++;b[i+1]=pr}else{pr*=p[i];b[i+1]=pr}
cc[i+1]=zc}
let P=(s,x)=>cc[x]-cc[s]>0?0:b[x]/b[s];
let V=le+1,W=le+2;
d[0]=1;
for(let i=1;i<=le;i++)d[i]=d[i-1]*a[i-1];
for(let j=1;j<=k;j++){let n=c[j-1],u=j*V,v=(j-1)*V;
d[u]=0;
for(let i=1;i<=le;i++){let o=d[u+i-1]*a[i-1],s=i-n;
if(s>=0){let f=j==1?d[s]:s>=1?d[v+s-1]*a[s-1]:0;
if(f!=0){let w=P(s,i);if(w!=0)o+=f*w}}
d[u+i]=o}}
let Z=d[k*V+le];
if(!(Z>0))return false;
let kb=k*W;
e[kb+le]=1;
for(let i=le-1;i>=0;i--)e[kb+i]=e[kb+i+1]*a[i];
for(let j=k-1;j>=0;j--){let n=c[j],u=j*W,x=(j+1)*W;
e[u+le]=0;
for(let i=le-1;i>=0;i--){let o=e[u+i+1]*a[i],y=i+n;
if(y<=le){let f=j==k-1?e[kb+y]:y<le?e[x+y+1]*a[y]:0;
if(f!=0){let w=P(i,y);if(w!=0)o+=f*w}}
e[u+i]=o}}
for(let d2=0;d2<le;d2++)o[d2]=0;
for(let j=0;j<k;j++){let n=c[j],u=j*V,x=(j+1)*W;
for(let s=0;s+n<=le;s++){let y=s+n;
let f=j==0?d[s]:s>=1?d[u+s-1]*a[s-1]:0;
if(f==0){tf[s]=0;continue}
let r=j==k-1?e[kb+y]:y<le?e[x+y+1]*a[y]:0;
if(r==0){tf[s]=0;continue}
let w=P(s,y);
tf[s]=w==0?0:f*w*r}
tg[0]=0;
for(let s=0;s+n<=le;s++)tg[s+1]=tg[s]+tf[s];
for(let d2=0;d2<le;d2++){let lo=d2-n+1>0?d2-n+1:0,hi=d2<le-n?d2:le-n;
if(hi>=lo)o[d2]+=tg[hi+1]-tg[lo]}}
for(let d2=0;d2<le;d2++){let q=o[d2]/Z;
if(!(q>=0))q=0;else if(q>1)q=1;
o[d2]=q}
return true}
const sg=x=>1/(1+Math.exp(-x));
const lg=x=>{let c=x<.0001?.0001:x>.9999?.9999:x;return Math.log(c/(1-c))};
const cp=p=>p<.001?.001:p>.999?.999:p;
function G(z,g,st,t,bf,be,mR,mC){let w=z.w,h=z.h,N=w*h;
for(let i=0;i<25;i++){let dl=0;
for(let y=0;y<h;y++){let u=0;
for(let x=0;x<w;x++){let c=y*w+x;bf.e[x]=g[c]==1?1:g[c]==2?0:cp(sg(mC[c]));if(g[c]==0)u++}
if(u==0)continue;
if(++st.w>st.l){st.o=true;return false}
if(!F(bf.e,w,z.r[y],bf.f,t))return false;
for(let x=0;x<w;x++){let c=y*w+x;
if(g[c]!=0)continue;
let nm=lg(bf.f[x])-mC[c],d=.5*nm+.5*mR[c]-mR[c];
mR[c]=.5*nm+.5*mR[c];
let a=d<0?-d:d;if(a>dl)dl=a}}
for(let x=0;x<w;x++){let u=0;
for(let y=0;y<h;y++){let c=y*w+x;bf.e[y]=g[c]==1?1:g[c]==2?0:cp(sg(mR[c]));if(g[c]==0)u++}
if(u==0)continue;
if(++st.w>st.l){st.o=true;return false}
if(!F(bf.e,h,z.c[x],bf.f,t))return false;
for(let y=0;y<h;y++){let c=y*w+x;
if(g[c]!=0)continue;
let nm=lg(bf.f[y])-mR[c],d=.5*nm+.5*mC[c]-mC[c];
mC[c]=.5*nm+.5*mC[c];
let a=d<0?-d:d;if(a>dl)dl=a}}
if(dl<.005)break}
for(let c=0;c<N;c++)be[c]=g[c]==0?mR[c]+mC[c]:0;
return true}
function H(z,g){let w=z.w,h=z.h,be=-1,bn=1/0;
for(let y=0;y<h;y++){let n=0,f=-1;
for(let x=0;x<w;x++)if(g[y*w+x]==0){n++;if(f<0)f=y*w+x}
if(n>0&&n<bn){bn=n;be=f}}
for(let x=0;x<w;x++){let n=0,f=-1;
for(let y=0;y<h;y++)if(g[y*w+x]==0){n++;if(f<0)f=y*w+x}
if(n>0&&n<bn){bn=n;be=f}}
return be}
function I(z,g,cl,v,st,es,bf){let w=z.w,h=z.h,gr=g.slice();
gr[cl]=v;
let r=new UA(h);r[(cl/w)|0]=1;
let c=new UA(w);c[cl%w]=1;
return{gr,s:D(z,gr,st,r,c,es,bf)}}
function J(z,g,st,es,bf){let w=z.w,h=z.h;
let r=D(z,g,st,Y(h),Y(w),es,bf);
if(r!=1)return r;
for(let mv=true;mv;){mv=false;
for(let cl=0;cl<g.length;cl++){
if(g[cl]!=0)continue;
let a=I(z,g,cl,1,st,es,bf);
if(a.s==3)return 3;
if(a.s==0){g.set(a.gr);return 0}
let b=I(z,g,cl,2,st,es,bf);
if(b.s==3)return 3;
if(b.s==0){g.set(b.gr);return 0}
if(a.s==2&&b.s==2)return 2;
if(a.s==2){g.set(b.gr);mv=true;continue}
if(b.s==2){g.set(a.gr);mv=true;continue}
let ch=false;
for(let i=0;i<g.length;i++)if(g[i]==0&&a.gr[i]!=0&&a.gr[i]==b.gr[i]){g[i]=a.gr[i];ch=true}
if(ch){mv=true;
r=D(z,g,st,Y(h),Y(w),es,bf);
if(r!=1)return r}}}
return 1}
function K(z,g,st,es,bf,d){
if(st.w>st.l||d>600){st.o=true;return null}
let r=J(z,g,st,es,bf);
if(r==3){st.o=true;return null}
if(r==2)return null;
if(r==0)return g;
let cl=H(z,g);
if(cl<0)return null;
for(let v of[1,2]){let gr=g.slice();gr[cl]=v;
let x=K(z,gr,st,es,bf,d+1);
if(x)return x;
if(st.o)return null}
return null}
function L(z,bu){let ml=Math.max(z.w,z.h),mk=1;
for(let c of z.r)mk=Math.max(mk,c.length);
for(let c of z.c)mk=Math.max(mk,c.length);
let es=S(ml,mk),ws=T(ml,mk),bf=U(ml);
let st={w:0,l:bu,o:false};
let g=new IA(z.w*z.h);
let be=new FA(z.w*z.h);
let sn=[];
let w=z.w,h=z.h;
let r=D(z,g,st,Y(h),Y(w),es,bf);
if(r==0)return{g,s:true,w:st.w};
for(let rd=0;rd<100&&r==1&&!st.o;rd++){
let snp=g.slice();
sn.push(snp);
if(!G(z,g,st,ws,bf,be,new FA(z.w*z.h),new FA(z.w*z.h)))break;
let o=[];
for(let c=0;c<g.length;c++)if(g[c]==0)o.push(c);
if(o.length==0)break;
o.sort((a,b)=>Math.abs(be[b])-Math.abs(be[a]));
let th=2,dn=false;
for(let at=0;at<3&&!dn;at++){
g.set(snp);
let fx=0,bd=false;
for(let cl of o){
if(g[cl]!=0)continue;
if(fx>0&&Math.abs(be[cl])<th)break;
if(fx>=100)break;
let y=(cl/w)|0,x=cl%w;
let pre=g.slice();
g[cl]=be[cl]>=0?1:2;
let R=new UA(h);R[y]=1;
let Cc=new UA(w);Cc[x]=1;
let rr=D(z,g,st,R,Cc,es,bf);
if(rr==3){st.o=true;break}
if(rr==0)return{g,s:true,w:st.w};
if(rr==2){
g.set(pre);
g[cl]=be[cl]>=0?2:1;
let R2=new UA(h);R2[y]=1;
let C2=new UA(w);C2[x]=1;
let r2=D(z,g,st,R2,C2,es,bf);
if(r2==3){st.o=true;break}
if(r2==0)return{g,s:true,w:st.w};
if(r2==2){g.set(snp);bd=true;break}
fx++;continue}
fx++;r=1}
if(st.o)break;
if(bd){th+=1.5;continue}
if(fx==0)break;
r=D(z,g,st,Y(h),Y(w),es,bf);
if(r==0)return{g,s:true,w:st.w};
if(r==2){th+=1.5;continue}
dn=true}
if(!dn)break}
if(!st.o){
let s2={w:0,l:600000,o:false};
let sta=sn.slice().reverse();
for(let a of sta){
if(s2.w>=s2.l)break;
let at={w:0,l:Math.min(150000,s2.l-s2.w),o:false};
let x=K(z,a.slice(),at,es,bf,0);
s2.w+=at.w;
if(x){st.w+=s2.w;return{g:x,s:true,w:st.w}}}
st.w+=s2.w}
return{g,s:false,w:st.w}}
function M(tx){let ls=tx.trim().split('\n');
let p=ls[0].trim().split(/\s+/).map(Number);
let w=p[0],h=p[1];
let pc=s=>{let t=s.trim();return t===''||t==='0'?[]:t.split(/\s+/).map(Number)};
let r=[],c=[];
for(let y=0;y<h;y++)r.push(pc(ls[1+y]??'0'));
for(let x=0;x<w;x++)c.push(pc(ls[1+h+x]??'0'));
return{w,h,r,c}}
const IN=process.env.MAKEFUN_INPUT_DIR??'/input';
const OU=process.env.MAKEFUN_OUTPUT_DIR??'/output';
let ds=RD(IN).sort().filter(id=>{try{return ST(JN(IN,id)).isDirectory()}catch{return false}});
let it=ds.map(id=>({id,p:M(RF(JN(IN,id,'puzzle.txt'),'utf8'))}));
it.sort((a,b)=>a.p.w*a.p.h-b.p.w*b.p.h);
let pool=3000000;
let bl=it.filter(x=>x.p.w*x.p.h>2500).length;
for(let x of it){
let cl=x.p.w*x.p.h,bu;
if(cl<=1500)bu=Math.min(150000,pool);
else if(cl<=2500)bu=Math.min(400000,pool);
else{bu=Math.max(0,Math.floor(pool/Math.max(1,bl)));bl--}
bu=Math.max(bu,0);
let r=L(x.p,bu);
pool-=r.w;if(pool<0)pool=0;
let ls=[];
for(let y=0;y<x.p.h;y++){let s='';
for(let xx=0;xx<x.p.w;xx++)s+=r.g[y*x.p.w+xx]==1?'#':'.';
ls.push(s)}
MD(JN(OU,x.id),{recursive:true});
WF(JN(OU,x.id,'solution.txt'),ls.join('\n')+'\n')}
