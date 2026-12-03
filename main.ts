import*as F from'node:fs';
const{MAKEFUN_INPUT_DIR:IN='/input',MAKEFUN_OUTPUT_DIR:OUT='/output'}=process.env,TW=9e8,I32=Int32Array,F64=Float64Array,I8=Int8Array,U8=Uint8Array,U32=Uint32Array,mn=Math.min,mx2=Math.max,ab=Math.abs;
let K=0,RD=0;
function solve(W,H,rc,cc,cap){
const KS=K,BE=KS+cap,N=W*H,M=H+W,C=[],L=new I32(M),E=[],F=[],S=new I32(M),FM=new U32(M*4),E0=new U32(M*4),E1=new U32(M*4),AM=new U32(M*4),SM=new U32(M*4),SS=new U32(72*4),SA=new U32(4),TA=new U32(4);
function bd(li,cl,cs){C[li]=cs;L[li]=cs.length;const k=cl.length;let s=1;for(const c of cl)s+=c+1;S[li]=s;const e=new I32(s).fill(-1),f=new I32(s).fill(-1);
let o=0;for(let j=0;j<k;j++){e[o]=o;for(let r=0;r<cl[j];r++)f[o+r]=o+r+1;o+=cl[j]+1;e[o-1]=o}
e[s-1]=s-1;E[li]=e;F[li]=f;
for(let x=0;x<s;x++){const w=x>>5,b=1<<(x&31);if(f[x]>=0)FM[li*4+w]|=b;if(e[x]===x)E0[li*4+w]|=b;else if(e[x]===x+1)E1[li*4+w]|=b}
for(let x=s-(k?2:1);x<s;x++)AM[li*4+(x>>5)]|=1<<(x&31);
for(let w=0;w<4;w++)SM[li*4+w]=w*32+32<=s?-1:(s-w*32>0?(1<<(s-w*32))-1:0)}
for(let r=0;r<H;r++)bd(r,rc[r],I32.from({length:W},(_,x)=>r*W+x));
for(let c=0;c<W;c++)bd(H+c,cc[c],I32.from({length:H},(_,y)=>y*W+c));
const XL=mx2(W,H),XS=XL+2,FF=new F64(2*(XL+1)*XS),BF=FF.subarray((XL+1)*XS),V=new I8(XL),Q=new F64(XL),MR=new F64(N),MC=new F64(N);
function dp(li){const n=L[li],s=S[li],cs=C[li],e=E[li],f=F[li];K+=n*s;
const pp=i=>V[i]?V[i]===1?1:0:1/(1+Math.exp(-(li<H?MC[cs[i]]:MR[cs[i]])));
FF.fill(0);FF[0]=1;
for(let i=0;i<n;i++){const p=pp(i),b=i*s,nb=(i+1)*s;let mx=0;for(let x=0;x<s;x++){const w=FF[b+x];if(!w)continue;if(e[x]>=0)FF[nb+e[x]]+=w*(1-p);if(f[x]>=0)FF[nb+f[x]]+=w*p}for(let x=0;x<s;x++)if(FF[nb+x]>mx)mx=FF[nb+x];if(!(mx>0))return false;for(let x=0;x<s;x++)FF[nb+x]/=mx}
let tot=0;for(let x=0;x<s;x++)if((AM[li*4+(x>>5)]>>(x&31))&1){BF[n*s+x]=1;tot+=FF[n*s+x]}if(!(tot>0))return false;
for(let i=n-1;i>=0;i--){const p=pp(i),b=i*s,nb=(i+1)*s;let mx=0;for(let x=0;x<s;x++){let v=0;if(e[x]>=0)v+=(1-p)*BF[nb+e[x]];if(f[x]>=0)v+=p*BF[nb+f[x]];BF[b+x]=v;if(v>mx)mx=v}if(!(mx>0))return false;for(let x=0;x<s;x++)BF[b+x]/=mx}
for(let i=0;i<n;i++){const p=pp(i),b=i*s,nb=(i+1)*s;let nF=0,nE=0;for(let x=0;x<s;x++){const w=FF[b+x];if(!w)continue;if(f[x]>=0)nF+=w*p*BF[nb+f[x]];if(e[x]>=0)nE+=w*(1-p)*BF[nb+e[x]]}Q[i]=nF/(nF+nE)}
return true}
function dpB(li){const n=L[li],o=li*4;K+=n*4;
SA.fill(0);SS.fill(0,0,4);SA[0]=SS[0]=1;
for(let i=0;i<n;i++){const v=V[i];TA.fill(0);
if(v!==2){let cy=0;for(let w=0;w<4;w++){const t=SA[w]&FM[o+w];TA[w]=(t<<1)|cy;cy=t>>>31}}
if(v!==1){let cy=0;for(let w=0;w<4;w++){const u=SA[w]&E1[o+w];TA[w]|=(SA[w]&E0[o+w])|((u<<1)|cy);cy=u>>>31}}
let any=0;for(let w=0;w<4;w++){SA[w]=TA[w]&SM[o+w];any|=SA[w]}
if(!any)return false;
SS.set(SA,(i+1)*4)}
let acc=0;for(let w=0;w<4;w++)acc|=SA[w]&AM[o+w];
if(!acc)return false;
TA.set(AM.subarray(o,o+4));
for(let i=n-1;i>=0;i--){const v=V[i],q=i*4;
if(!v){let eOk=0,fOk=0,cy=0,cy2=0;
for(let w=0;w<4;w++){const x=SS[q+w],u=x&E1[o+w],t=x&FM[o+w];
eOk|=((x&E0[o+w])|((u<<1)|cy))&TA[w];cy=u>>>31;
fOk|=((t<<1)|cy2)&TA[w];cy2=t>>>31}
Q[i]=eOk?(fOk?0.5:0):1}
SA.fill(0);
if(v!==2){let cy=0;for(let w=3;w>=0;w--){SA[w]=(((TA[w]>>>1)|cy)&FM[o+w]);cy=TA[w]<<31}}
if(v!==1){let cy=0;for(let w=3;w>=0;w--){SA[w]|=(TA[w]&E0[o+w])|(((TA[w]>>>1)|cy)&E1[o+w]);cy=TA[w]<<31}}
TA.set(SA)}
return true}
const pr=(g,sd)=>{const q=[...sd];
while(q.length){const li=q.pop();if(K>BE)return-1;const n=L[li],cs=C[li];for(let i=0;i<n;i++)V[i]=g[cs[i]];
if(!dpB(li))return 0;
for(let i=0;i<n;i++)if(!V[i]&&(Q[i]===1||Q[i]===0)){g[cs[i]]=Q[i]===1?1:2;q.push(li<H?H+i:i)}}
return 1};
function bp(g){for(let sw=0;sw<60;sw++){let md=0;
for(let li=0;li<M;li++){if(K>BE)return-2;const cs=C[li],n=L[li];for(let i=0;i<n;i++)V[i]=g[cs[i]];if(!dp(li))return-1;const m1=li<H?MR:MC,m2=li<H?MC:MR;
for(let i=0;i<n;i++){const ci=cs[i];if(g[ci])continue;const q=mn(1-1e-12,mx2(1e-12,Q[i]));let t=mn(40,mx2(-40,Math.log(q/(1-q))-m2[ci]));const nv=m1[ci]*0.3+t*0.7;md=mx2(md,ab(nv-m1[ci]));m1[ci]=nv}}
if(md<0.001)break}
return 1}
const AL=[...Array(M).keys()];
function dm(g,t0){for(let rd=0;rd<8;rd++){if(g.filter(v=>!v).length<=350)return 1;const br=bp(g);if(br<0)return br===-1?0:-1;
const th=t0-mn(4,rd>>1)*1.5;let fx=0;
for(let i=0;i<N;i++){if(g[i])continue;if((MR[i]>th&&MC[i]>th)||(MR[i]<-th&&MC[i]<-th)){g[i]=MR[i]+MC[i]>=0?1:2;fx++}}
if(fx){const r=pr(g,AL);if(r!==1)return r}}return 1}
const g0=new I8(N),pr0=pr(g0,AL);
bp(g0);
const FBK=I8.from(g0,(v,i)=>v||(MR[i]+MC[i]>=0?1:2));
function lcgSolve(facts,endK){
const AS=new I8(N+1),LV=new I32(N+1),RS=new I32(N+1).fill(-1),RST=[],AC=new F64(N+1),PH=new I8(N+1).fill(1),SN=new U8(N+1),TR=[],TL=[],LC2=[],WT=Array.from({length:2*(N+1)},()=>[]),GM=new I8(N);
const li2=l=>l>0?2*l:-2*l+1;
function en(l,rc2){const v=ab(l),val=l>0?1:-1;if(AS[v])return;AS[v]=val;GM[v-1]=val===1?1:2;LV[v]=TL.length;RS[v]=rc2;TR.push(l);const c0=(v-1)%W;for(const q of[(v-1-c0)/W,H+c0])if(!IL[q]){IL[q]=1;LQ.push(q)}}
const IL=new U8(M),LQ=[];let QH=0;
function pg(){for(;;){
while(QH<TR.length){const p=TR[QH++],wl=WT[li2(-p)];K+=wl.length*8;
for(const ci of wl){const l=LC2[ci];let un=0,ul=0,sat=false;
for(const q of l){const v2=q>0?AS[q]:-AS[-q];if(v2===1){sat=true;break}if(v2===0){un++;ul=q;if(un>1)break}}
if(sat||un>1)continue;
if(!un)return l;
en(ul,-ci-2)}}
if(!LQ.length)return null;
const li=LQ.pop();IL[li]=0;const n=L[li],cs=C[li];
for(let i=0;i<n;i++)V[i]=GM[cs[i]];
const sn=[];for(let j=0;j<n;j++)if(V[j])sn.push(V[j]>1?cs[j]+1:-(cs[j]+1));
if(!dpB(li))return sn;
for(let i=0;i<n;i++){if(V[i]||(Q[i]!==1&&Q[i]!==0))continue;
const lit=Q[i]===1?cs[i]+1:-(cs[i]+1),rl=[lit,...sn];
if(AS[cs[i]+1]){if((AS[cs[i]+1]>0)!==(lit>0))return rl;continue}
en(lit,RST.push(rl)-1)}
if(K>endK)return 1}}
for(let i=0;i<N;i++){const sm=MR[i]+MC[i];AC[i+1]=1+20*ab(1/(1+Math.exp(-sm))-0.5);PH[i+1]=sm>=0?1:-1}
let VI=1;
function cx(lvl){if(TL.length<=lvl)return;const tg=TL[lvl];K+=(TR.length-tg)*2;
for(let i=TR.length-1;i>=tg;i--){const v=ab(TR[i]);PH[v]=AS[v];AS[v]=0;GM[v-1]=0;RS[v]=-1}
TR.length=tg;QH=mn(QH,tg);TL.length=lvl}
function an(cl){const ln=[0];let pC=0,p=0,idx=TR.length-1,lits=cl;const cL=TL.length;
do{K+=lits.length*30;for(const q of lits){if(q===p)continue;const v=ab(q);
if(!SN[v]&&LV[v]>0){AC[v]+=VI;SN[v]=1;if(LV[v]>=cL)pC++;else ln.push(q)}}
while(!SN[ab(TR[idx--])]){}
p=TR[idx+1];SN[ab(p)]=0;pC--;if(pC>0){const r=RS[ab(p)];lits=r>=0?RST[r]:LC2[-r-2]}}while(pC>0);
ln[0]=-p;
let bt=0;for(let i=1;i<ln.length;i++){SN[ab(ln[i])]=0;bt=mx2(bt,LV[ab(ln[i])])}
return[ln,bt]}
facts.forEach((v,i)=>{if(v)en(v===1?i+1:-i-1,-1)});
IL.fill(1);LQ.push(...AL)
let cf=pg(),result=cf===1?1:cf?2:0;
while(!result){
if(!cf){let v=0,bv2=-1;K+=N;for(let i=1;i<=N;i++)if(!AS[i]&&AC[i]>bv2){bv2=AC[i];v=i}
if(!v){result=3;break}
TL.push(TR.length);en(PH[v]*v,-1);cf=pg()}
while(cf&&cf!==1){if(TL.length===0){result=2;break}
const[ln,bt]=an(cf);cx(bt);const ci=LC2.push(ln)-1;for(const l of ln)WT[li2(l)].push(ci);en(ln[0],-ci-2);VI=mn(VI/0.95,1e30);cf=pg()}
if(cf===1)result=1}
if(result===3){const g=new I8(N);for(let i=0;i<N;i++)g[i]=AS[i+1]>0?1:2;return g}
return null}
if(pr0===1){
for(const th of(RD===0?[9,6]:RD===1?[7,4.5]:[11,8,5])){if(K>KS+cap*0.35)break;const g=I8.from(g0);const dr=dm(g,th);if(dr!==1)continue;
const r2=lcgSolve(g,mn(BE,K+cap*0.3));if(r2)return[r2,true];
if(K>BE)break}}
if(K<=BE){const r=lcgSolve(g0,BE);if(r)return[r,true]}
return[FBK,false]}
function parse(t){const ls=t.trim().split('\n'),[W,H]=ls[0].split(/\s+/).map(Number),cl=s=>{const a=s.trim().split(/\s+/).map(Number);return a[0]?a:[]},rows=[],cols=[];
for(let i=0;i<H;i++)rows.push(cl(ls[1+i]));for(let i=0;i<W;i++)cols.push(cl(ls[1+H+i]));return[W,H,rows,cols]}
const ids=F.readdirSync(IN).filter(d=>/^i\d+$/.test(d)).sort();
const PZ=ids.map(id=>[id,...parse(F.readFileSync(`${IN}/${id}/puzzle.txt`,'utf8'))]);
const WT2=PZ.map(([,W,H])=>(W*H)**1.3),WS=WT2.reduce((a,b)=>a+b,0);
const caps=WT2.map(w=>TW*(w/WS+1/PZ.length)*0.3);
const RES=new Array(PZ.length);
for(let k=0;k<PZ.length;k++){const[,W,H,rows,cols]=PZ[k];RES[k]=solve(W,H,rows,cols,caps[k])}
for(let rd=0;rd<4;rd++){RD=rd+1;const un=[];for(let k=0;k<PZ.length;k++)if(!RES[k][1])un.push(k);
if(!un.length)break;const rem=mx2(0,TW-K);if(rem<2e7)break;
let ws2=0;for(const k of un)ws2+=WT2[k];let prog=false;
for(const k of un){const[,W,H,rows,cols]=PZ[k];const r=solve(W,H,rows,cols,mx2(3e7,rem*WT2[k]/ws2));if(r[1]){RES[k]=r;prog=true}}
if(!prog)break}
for(let k=0;k<PZ.length;k++){const[id,W,H]=PZ[k],g=RES[k][0];F.mkdirSync(`${OUT}/${id}`,{recursive:true});let t='';
for(let r=0;r<H;r++)t+=[...g.slice(r*W,r*W+W)].map(v=>v<2?'#':'.').join('')+'\n';
F.writeFileSync(`${OUT}/${id}/solution.txt`,t)}
