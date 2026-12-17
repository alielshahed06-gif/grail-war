/* Anime hero — mesh, skeleton and animation ported from the WebGL2 ronin build
   (alielshahed06-gif/ronin-tower-webgl, BUILD 13) into Three.js, so the player in
   صراع الكأس reads like that character. Nothing else from that build comes across:
   the world, lighting, HUD and camera stay the game's own. */
import * as THREE from 'three';
(function(){
const PI=Math.PI, TAU=PI*2;
const clamp=(x,a,b)=>x<a?a:x>b?b:x, lerp=(a,b,t)=>a+(b-a)*t;
const smooth=t=>{t=clamp(t,0,1);return t*t*(3-2*t)};
const hex=h=>[(h>>16&255)/255,(h>>8&255)/255,(h&255)/255];
const vadd=(a,b)=>[a[0]+b[0],a[1]+b[1],a[2]+b[2]], vsub=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]],
      vscl=(a,s)=>[a[0]*s,a[1]*s,a[2]*s], vlen=a=>Math.hypot(a[0],a[1],a[2]),
      vnorm=a=>{const l=vlen(a)||1;return[a[0]/l,a[1]/l,a[2]/l]},
      vcross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],
      vdot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
function qmul(a,b){return[a[3]*b[0]+a[0]*b[3]+a[1]*b[2]-a[2]*b[1],a[3]*b[1]-a[0]*b[2]+a[1]*b[3]+a[2]*b[0],a[3]*b[2]+a[0]*b[1]-a[1]*b[0]+a[2]*b[3],a[3]*b[3]-a[0]*b[0]-a[1]*b[1]-a[2]*b[2]]}
function qrot(q,v){const t=vscl(vcross(q,v),2),c=vcross(q,t);return[v[0]+q[3]*t[0]+c[0],v[1]+q[3]*t[1]+c[1],v[2]+q[3]*t[2]+c[2]]}
function qeuler(x,y,z){const a=Math.sin(x/2),b=Math.cos(x/2),c=Math.sin(y/2),d=Math.cos(y/2),e=Math.sin(z/2),f=Math.cos(z/2);return qmul(qmul([0,c,0,d],[a,0,0,b]),[0,0,e,f])}
function qfromto(a,b){a=vnorm(a);b=vnorm(b);const d=vdot(a,b);if(d<-.9999)return[1,0,0,0];const c=vcross(a,b),q=[c[0],c[1],c[2],1+d],l=Math.hypot(q[0],q[1],q[2],q[3])||1;return q.map(x=>x/l)}
function qinv(q){return[-q[0],-q[1],-q[2],q[3]]}
function qnlerp(a,b,t){const s=a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3]<0?-1:1,q=a.map((v,i)=>lerp(v,b[i]*s,t)),l=Math.hypot(q[0],q[1],q[2],q[3])||1;return q.map(v=>v/l)}
const mix=(a,b,t)=>[lerp(a[0],b[0],t),lerp(a[1],b[1],t),lerp(a[2],b[2],t)];
function mTRS(p,yaw,s,rx,rz){const q=qeuler(rx||0,yaw||0,rz||0),[x,y,z,w]=q;
  const S=Array.isArray(s)?s:[s,s,s];
  return new Float32Array([(1-2*(y*y+z*z))*S[0],2*(x*y+z*w)*S[0],2*(x*z-y*w)*S[0],0,
    2*(x*y-z*w)*S[1],(1-2*(x*x+z*z))*S[1],2*(y*z+x*w)*S[1],0,
    2*(x*z+y*w)*S[2],2*(y*z-x*w)*S[2],(1-2*(x*x+y*y))*S[2],0,p[0],p[1],p[2],1])}
function mQ(q,p){const[x,y,z,w]=q;return new Float32Array([1-2*(y*y+z*z),2*(x*y+z*w),2*(x*z-y*w),0,2*(x*y-z*w),1-2*(x*x+z*z),2*(y*z+x*w),0,2*(x*z+y*w),2*(y*z-x*w),1-2*(x*x+y*y),0,p[0],p[1],p[2],1])}

/* geometry builder: 18 floats per vertex = pos3, normal3, colour3, bones4, weights4, matId */
class Geo{
  constructor(){this.v=[];this.i=[];this.n=0;this.M=null;this.b=[0,0,0,0];this.w=[1,0,0,0];this.mat=0}
  vert(p,n,c){
    if(this.M){const m=this.M;
      p=[m[0]*p[0]+m[4]*p[1]+m[8]*p[2]+m[12],m[1]*p[0]+m[5]*p[1]+m[9]*p[2]+m[13],m[2]*p[0]+m[6]*p[1]+m[10]*p[2]+m[14]];
      n=vnorm([m[0]*n[0]+m[4]*n[1]+m[8]*n[2],m[1]*n[0]+m[5]*n[1]+m[9]*n[2],m[2]*n[0]+m[6]*n[1]+m[10]*n[2]])}
    this.v.push(p[0],p[1],p[2],n[0],n[1],n[2],c[0],c[1],c[2],this.b[0],this.b[1],this.b[2],this.b[3],this.w[0],this.w[1],this.w[2],this.w[3],this.mat);
    return this.n++}
  bone(a,b,t){this.b=[a,b||0,0,0];this.w=[1-(t||0),t||0,0,0]}
  box(x,y,z,sx,sy,sz,c,yaw){
    yaw=yaw||0;const s=Math.sin(yaw),k=Math.cos(yaw),id=[];
    for(let q=0;q<8;q++){const a=(q&1?.5:-.5)*sx,b=(q&2?.5:-.5)*sy,d=(q&4?.5:-.5)*sz;
      const n=vnorm([Math.sign(a)*k+Math.sign(d)*s,Math.sign(b),-Math.sign(a)*s+Math.sign(d)*k]);
      id.push(this.vert([x+a*k+d*s,y+b,z-a*s+d*k],n,c))}
    for(const f of[[0,2,3,1],[4,5,7,6],[0,1,5,4],[2,6,7,3],[0,4,6,2],[1,3,7,5]])
      this.i.push(id[f[0]],id[f[1]],id[f[2]],id[f[0]],id[f[2]],id[f[3]])}
  loft(R,sides,col,caps,wf){
    const rows=[];
    for(const r of R){const row=[],g=r.gap||0,open=R.some(q=>q.gap);
      for(let j=0;j<=sides;j++){const a=open?g+(TAU-2*g)*j/sides:TAU*j/sides;
        if(wf)wf(this,r,a);else if(r.b)this.bone(r.b[0],r.b[1],r.b[2]);
        row.push(this.vert([r.c[0]+Math.sin(a)*r.rx,r.c[1],r.c[2]+Math.cos(a)*r.rz],
          vnorm([Math.sin(a)/(r.rx+.01),0,Math.cos(a)/(r.rz+.01)]),r.col||col))}
      rows.push(row)}
    const up=R[R.length-1].c[1]>R[0].c[1];
    for(let k=0;k<rows.length-1;k++)for(let j=0;j<sides;j++){
      const a=rows[k][j],b=rows[k][j+1],c=rows[k+1][j],d=rows[k+1][j+1];
      if(up)this.i.push(a,b,c,b,d,c);else this.i.push(a,c,b,b,c,d)}
    if(caps!==false)for(const e of[0,R.length-1]){const r=R[e],top=(e>0)==up;
      if(wf)wf(this,r,0);else if(r.b)this.bone(r.b[0],r.b[1],r.b[2]);
      const m=this.vert(r.c,[0,top?1:-1,0],r.col||col);
      for(let j=0;j<sides;j++){const a=rows[e][j],b=rows[e][j+1];if(top)this.i.push(m,a,b);else this.i.push(m,b,a)}}}
  cyl(x,y,z,r0,r1,h,sides,c){this.loft([{c:[x,y,z],rx:r0,rz:r0},{c:[x,y+h,z],rx:r1,rz:r1}],sides,c)}
  ball(x,y,z,rx,ry,rz,c,sides,rows){
    sides=sides||10;rows=rows||6;const R=[];
    for(let k=0;k<=rows;k++){const t=-PI/2+PI*k/rows,q=Math.max(Math.cos(t),.02);
      R.push({c:[x,y+Math.sin(t)*ry,z],rx:rx*q,rz:rz*q})}
    this.loft(R,sides,c)}
}

/* toon ramp for the cel look (four flat steps) */
const RAMP=(()=>{const px=[];[70,140,215,255].forEach(v=>px.push(v,v,v,255));
  const t=new THREE.DataTexture(new Uint8Array(px),4,1,THREE.RGBAFormat);
  t.minFilter=THREE.NearestFilter;t.magFilter=THREE.NearestFilter;t.generateMipmaps=false;t.needsUpdate=true;return t})();

const s2l=c=>c<=0.04045?c/12.92:Math.pow((c+0.055)/1.055,2.4);
function toGeometry(g){
  const n=g.n, pos=new Float32Array(n*3), nor=new Float32Array(n*3), col=new Float32Array(n*3),
        si=new Uint16Array(n*4), sw=new Float32Array(n*4);
  for(let i=0;i<n;i++){const o=i*18;
    pos[i*3]=g.v[o];pos[i*3+1]=g.v[o+1];pos[i*3+2]=g.v[o+2];
    nor[i*3]=g.v[o+3];nor[i*3+1]=g.v[o+4];nor[i*3+2]=g.v[o+5];
    col[i*3]=s2l(g.v[o+6]);col[i*3+1]=s2l(g.v[o+7]);col[i*3+2]=s2l(g.v[o+8]);
    si[i*4]=g.v[o+9];si[i*4+1]=g.v[o+10];si[i*4+2]=g.v[o+11];si[i*4+3]=g.v[o+12];
    sw[i*4]=g.v[o+13];sw[i*4+1]=g.v[o+14];sw[i*4+2]=g.v[o+15];sw[i*4+3]=g.v[o+16];}
  const out=new Float32Array(n);
  for(let i=0;i<n;i++) out[i]=(g.v[i*18+17]===5)?0:1;
  const geo=new THREE.BufferGeometry();
  geo.setAttribute('aOut',new THREE.BufferAttribute(out,1));
  geo.setAttribute('position',new THREE.BufferAttribute(pos,3));
  geo.setAttribute('normal',new THREE.BufferAttribute(nor,3));
  geo.setAttribute('color',new THREE.BufferAttribute(col,3));
  geo.setAttribute('skinIndex',new THREE.Uint16BufferAttribute(si,4));
  geo.setAttribute('skinWeight',new THREE.BufferAttribute(sw,4));
  geo.setIndex(new THREE.BufferAttribute(new Uint32Array(g.i),1));
  geo.computeBoundingSphere();
  return geo;
}

/* ---------------- skeleton ---------------- */
const BN=[], BI={};
function addBone(name,parent,pos){BI[name]=BN.length;BN.push({name,p:parent===null?-1:BI[parent],bind:pos,spring:false});return BI[name]}
addBone('hips',null,[0,1.02,0]);addBone('spine','hips',[0,1.15,0]);addBone('chest','spine',[0,1.31,0]);
addBone('neck','chest',[0,1.53,0]);addBone('head','neck',[0,1.61,0]);
for(const[s,x]of[['L',1],['R',-1]]){
  addBone('clav'+s,'chest',[.06*x,1.46,0]);addBone('arm'+s,'clav'+s,[.185*x,1.46,0]);
  addBone('fore'+s,'arm'+s,[.215*x,1.18,0]);addBone('hand'+s,'fore'+s,[.24*x,.93,0]);
  addBone('thigh'+s,'hips',[.095*x,.98,0]);addBone('shin'+s,'thigh'+s,[.105*x,.54,0]);addBone('foot'+s,'shin'+s,[.11*x,.1,0]);}
addBone('sword','handR',[-.24,.87,.02]);addBone('saya','hips',[.17,1.04,.06]);
const CH=[];
function addChain(name,parent,pts,stiff,grav,rad){
  const ids=[];let par=parent;
  for(let i=0;i<pts.length-1;i++){const n=name+i;ids.push(addBone(n,par,pts[i]));BN[BI[n]].spring=true;par=n}
  const c={ids,par:BI[parent],pts,stiff,grav,rad,damp:2.6,x:pts.map(p=>p.slice()),v:pts.map(()=>[0,0,0])};
  CH.push(c);return c}
const PONY=[],BANG=[],SKIRT=[],SLEEVE=[],SIDE=[];
for(let k=0;k<4;k++){
  const ox=[-.026,.016,.030,-.008][k],oz=[.008,-.006,.010,-.010][k],endY=[1.08,1.24,1.15,1.02][k],sw=[.010,-.013,.015,-.007][k],path=[];
  for(let j=0;j<7;j++){const t=j/6,y=lerp(1.844,endY,Math.pow(t,.94));
    const z=lerp(-.050,-.150,Math.pow(t,.62))+Math.sin(t*2.2+k*.7)*.010+sw*t*t;
    const x=ox*(1+t*.5)+Math.sin(t*2.6+k*1.9)*.007;
    path.push([x,y,z+oz]);}
  PONY.push(addChain('pony'+k+'_','head',path,.10,7,.020));}
PONY.forEach((c,k)=>{if(k!=1)c.follow=PONY[1]});
for(let k=0;k<9;k++){const a=(k-4)*.255+(k%2?.05:-.03),s=Math.sin(a),c=Math.cos(a),l=[.058,.094,.072,.055,.088,.108,.064,.082,.070][k];
  BANG.push(addChain('bang'+k+'_','head',[[s*.086,1.824,c*.090],[s*.100,1.824-l*.52,c*.104],[s*(.104+(k%3)*.006),1.824-l,c*.110]],.42,0,.006));}
for(const s of[1,-1])for(let k=0;k<2;k++){const x=s*(.086+k*.012),z=.014-k*.028;
  SIDE.push(addChain('side'+(s>0?'L':'R')+k,'head',[[x,1.796,z],[x*1.05,1.700,z+.014],[x*1.06,1.596,z+.022],[x*1.05,1.470,z+.010]],.55,0,.010));}
for(let k=0;k<10;k++){const a=TAU*k/10,s=Math.sin(a),c=Math.cos(a),pts=[];
  for(let j=0;j<4;j++)pts.push([s*(.146+j*.040),1.0-j*.17,c*(.116+j*.038)]);
  SKIRT.push(addChain('skirt'+k+'_','hips',pts,.13,8,.03));}
for(const[s,x]of[['L',1],['R',-1]])for(const z of[.062,-.062]){
  SLEEVE.push(addChain('slv'+s+(z>0?'f':'b'),'arm'+s,[[.136*x,1.470,z],[.152*x,1.255,z*1.18],[.164*x,1.045,z*1.30]],.16,7,.02));}
// capes hang from the chest: three panels down the back
const CAPE=[];
for(let k=0;k<3;k++){const a=(k-1)*0.30;
  CAPE.push(addChain('cape'+k+'_','chest',[[Math.sin(a)*.16,1.42,-.15],[Math.sin(a)*.21,1.12,-.24],[Math.sin(a)*.25,.82,-.30],[Math.sin(a)*.27,.54,-.33]],.11,6,.03));}
// which chains each character actually wears
const CHAINS={
  samurai:PONY.concat(BANG,SIDE,SKIRT,SLEEVE),
  saber:BANG.concat(SIDE,CAPE),
  gilgamesh:BANG.concat(CAPE),
  alexander:BANG.concat(CAPE)
};

/* ---------------- palette ---------------- */
const C={skin:hex(0xf3dccb),skin2:hex(0xc4a29c),skin3:hex(0x8a6a63),hair:hex(0x151219),hair2:hex(0x272231),
  kim:hex(0x24222d),kim2:hex(0x1b1922),kim3:hex(0x33303d),sash:hex(0xd6cab0),cord:hex(0x2a2028),
  crest:hex(0xefe8d8),eye:hex(0x7fe0c4),eyeD:hex(0x123029),lash:hex(0x0b0910),steel:hex(0xdce8f0),
  steelD:hex(0x7c8c97),wood:hex(0x231a1a),tabi:hex(0xc6bdae),tabiD:hex(0x2b2833),sandal:hex(0x6a5637),
  soleTop:hex(0x1e1a16),straw:hex(0x9a8154),band:hex(0x7a7365),gold:hex(0xc9a86a)};

function ribbon(g,pts,nrms,widths,col,bones){
  const N=pts.length,vs=[];
  for(let i=0;i<N;i++){const p=pts[i],n=nrms[i],
    t=i===0?vsub(pts[1],pts[0]):i===N-1?vsub(pts[N-1],pts[N-2]):vsub(pts[i+1],pts[i-1]);
    const wd=vnorm(vcross(n,t)),h=widths[i];if(bones)g.bone.apply(g,bones(i));
    vs.push(g.vert([p[0]+wd[0]*h,p[1]+wd[1]*h,p[2]+wd[2]*h],n,col),
            g.vert([p[0]-wd[0]*h,p[1]-wd[1]*h,p[2]-wd[2]*h],n,col))}
  for(let i=0;i<N-1;i++){const a=vs[i*2],b=vs[i*2+1],c=vs[(i+1)*2],d=vs[(i+1)*2+1];g.i.push(a,c,b,b,c,d)}}
function crescent(g,size,col){
  const segs=10,R=size,r=size*.80,cx=size*.36;
  for(let i=0;i<segs;i++){const a=-1.30+2.6*i/segs,b=-1.30+2.6*(i+1)/segs;
    const v0=g.vert([Math.cos(a)*R,Math.sin(a)*R,0],[0,0,1],col),v1=g.vert([Math.cos(b)*R,Math.sin(b)*R,0],[0,0,1],col),
          v2=g.vert([cx+Math.cos(a)*r,Math.sin(a)*r,0],[0,0,1],col),v3=g.vert([cx+Math.cos(b)*r,Math.sin(b)*r,0],[0,0,1],col);
    g.i.push(v0,v2,v1,v1,v2,v3)}}
function hairDome(g,B){
  const P=[[1.596,.068,.076],[1.630,.080,.089],[1.664,.089,.096],[1.700,.094,.100],[1.736,.096,.102],[1.772,.094,.100],[1.806,.088,.094],[1.832,.076,.082],[1.850,.056,.062],[1.861,.028,.032],[1.866,.006,.008]];
  const prof=y=>{let i=0;while(i<P.length-2&&y>P[i+1][0])i++;const a=P[i],b=P[i+1],t=clamp((y-a[0])/(b[0]-a[0]),0,1);return[a[1]+(b[1]-a[1])*t,a[2]+(b[2]-a[2])*t]};
  const TOP=1.866;
  const hAt=a=>{const f=Math.cos(a);return 1.700+.100*Math.pow(Math.max(0,f),1.2)-.060*Math.pow(Math.max(0,-f),.8)+.010*Math.sin(a*5.7)+.007*Math.sin(a*11.3+1.1)};
  const NA=46,NR=13,rows=[];g.bone(B('head'));
  for(let j=0;j<=NR;j++){const v=j/NR,row=[];
    for(let i=0;i<=NA;i++){const a=TAU*i/NA,h=hAt(a),y=h+(TOP-h)*Math.pow(v,.78),[rx,rz]=prof(y),
      rip=1+.016*Math.sin(a*7.3+1.7)+.008*Math.sin(a*13.9);
      const sx=rx*rip+.007,sz=rz*rip+.007;
      row.push(g.vert([Math.sin(a)*sx,y,Math.cos(a)*sz],vnorm([Math.sin(a)/sx,.4*v*v,Math.cos(a)/sz]),C.hair))}
    rows.push(row)}
  for(let j=0;j<NR;j++)for(let i=0;i<NA;i++){const a=rows[j][i],b=rows[j][i+1],c=rows[j+1][i],d=rows[j+1][i+1];g.i.push(a,b,c,b,d,c)}}

/* ---------------- the mesh ---------------- */
function buildHeroGeo(style){
  return style==='samurai'?buildSamuraiGeo():buildArmouredGeo(style);
}
function buildSamuraiGeo(){
  const g=new Geo(),B=n=>BI[n];
  const ring=(x,y,z,rx,rz,a,b,t,col,gap)=>({c:[x,y,z],rx,rz,b:[B(a),b?B(b):0,t||0],col,gap:gap||0});
  // body: tall and lean
  g.mat=3;
  g.loft([ring(0,.955,0,.110,.082,'hips'),ring(0,1.08,0,.098,.072,'hips','spine',.55),ring(0,1.20,0,.094,.068,'spine','chest',.5),
    ring(0,1.32,.004,.116,.080,'chest'),ring(0,1.42,0,.128,.080,'chest'),ring(0,1.475,0,.080,.058,'chest','neck',.4)],16,C.skin);
  g.loft([ring(0,1.44,.006,.044,.043,'chest','neck',.5),ring(0,1.535,.010,.038,.040,'neck','head',.6),ring(0,1.578,.012,.036,.039,'head')],12,C.skin);
  for(const s of[1,-1])g.ball(.040*s,1.428,.062,.046,.008,.012,C.skin2,8,4);
  for(const[s,x]of[['L',1],['R',-1]]){
    const T='thigh'+s,S='shin'+s,F='foot'+s,A='arm'+s,E='fore'+s,H='hand'+s;
    g.mat=4;
    g.loft([ring(.082*x,1.00,0,.070,.080,T),ring(.088*x,.80,0,.072,.080,T),ring(.092*x,.62,0,.074,.082,T,S,.3),
      ring(.093*x,.50,0,.076,.084,T,S,.8),ring(.095*x,.32,0,.066,.074,S),ring(.098*x,.19,0,.044,.052,S),ring(.098*x,.12,0,.037,.043,S,F,.3)],14,C.kim2);
    g.bone(B(F));
    g.loft([ring(.098*x,.112,.002,.034,.040,F),ring(.098*x,.078,.006,.039,.049,F),ring(.099*x,.048,.018,.041,.055,F),
      ring(.099*x,.026,.044,.038,.048,F),ring(.099*x,.018,.076,.030,.030,F)],10,C.tabiD);
    g.box(.099*x,.006,.048,.070,.009,.214,C.sandal);
    g.box(.099*x,.013,.048,.058,.003,.202,C.soleTop);
    g.box(.099*x,.030,.016,.010,.011,.052,C.cord);
    g.box(.099*x,.030,.044,.060,.009,.011,C.cord);
    g.mat=4;g.bone(B(A),B('clav'+s),.3);
    g.loft([ring(.132*x,1.472,0,.052,.058,'clav'+s,A,.4),ring(.144*x,1.38,0,.056,.062,A),ring(.152*x,1.25,0,.050,.056,A,E,.55),ring(.158*x,1.16,0,.042,.048,E)],12,C.kim);
    g.mat=3;g.bone(B(E),B(A),.4);
    g.loft([ring(.160*x,1.17,0,.031,.033,E),ring(.168*x,1.05,0,.028,.030,E),ring(.176*x,.955,0,.023,.025,E,H,.5)],10,C.band);
    g.bone(B(H));g.ball(.180*x,.895,.004,.023,.050,.032,C.kim2,10,5);
    if(x<0){g.mat=4;g.bone(B(E));for(let k=0;k<8;k++){const t=k/8,y=1.148-t*.180,cx=.160*x+t*.016,r=.036-t*.010;
      g.loft([ring(cx,y,0,r,r,E),ring(cx,y-.027,0,r,r,E)],10,C.band,false)}}}
  // kimono, open at the chest
  g.mat=4;
  const KR=[[1.00,.140,.108,.03],[1.10,.128,.098,.10],[1.21,.120,.090,.22],[1.31,.132,.096,.36],[1.41,.148,.098,.48],[1.475,.158,.092,.60],[1.545,.096,.074,.86]];
  g.loft(KR.map(q=>ring(0,q[0],0,q[1],q[2],q[0]>1.42?'chest':q[0]>1.15?'chest':'hips',q[0]>1.36?'spine':null,q[0]>1.36?.4:.5,null,q[3])),22,C.kim,false);
  for(const s of[1,-1]){const P=[],Nn=[],W=[];
    for(const q of KR){const y=q[0],rx=q[1],rz=q[2],a=q[3];
      const P0=[Math.sin(a)*rx*s,y,Math.cos(a)*rz],n=vnorm([Math.sin(a)/rx*s,0,Math.cos(a)/rz]);
      P.push([P0[0]+n[0]*.005,y,P0[2]+n[2]*.005]);Nn.push(n);W.push(.020+.014*(1-(y-1.0)/.5))}
    ribbon(g,P,Nn,W,C.kim3,i=>KR[i][0]>1.34?[B('chest'),0,0]:[B('spine'),B('hips'),.5]);}
  // sash and cord
  g.mat=4;g.bone(B('hips'));
  g.loft([ring(0,.960,0,.148,.114,'hips'),ring(0,.995,0,.151,.117,'hips'),ring(0,1.062,0,.142,.108,'hips','spine',.35)],20,C.sash);
  g.loft([ring(0,1.006,0,.154,.120,'hips'),ring(0,1.014,0,.154,.120,'hips')],20,C.cord,false);
  g.loft([ring(0,1.036,0,.153,.119,'hips'),ring(0,1.044,0,.153,.119,'hips')],20,C.cord,false);
  g.box(.012,1.020,.120,.050,.048,.026,C.sash);g.box(.012,1.020,.132,.042,.040,.018,C.cord);
  for(const s of[1,-1]){g.box(.012+s*.026,.958,.128,.024,.09,.012,C.sash);g.box(.012+s*.026,.906,.132,.017,.045,.010,C.cord)}
  // skirt with pleats and a torn hem
  const sk=[];for(let j=0;j<7;j++){const t=j/6;sk.push({c:[0,1.0-t*.50,0],rx:.148+t*.108,rz:.118+t*.100,j:t*3})}
  g.loft(sk,40,C.kim,false,(G,r,a)=>{const u=a/TAU*10,k=Math.floor(u)%10,k2=(k+1)%10,f=u-Math.floor(u),s=Math.min(2,Math.floor(r.j)),h=r.j-s;
    const lo=c=>SKIRT[c].ids[s],hi=c=>SKIRT[c].ids[Math.min(2,s+1)],m=h*.5;
    G.b=[lo(k),lo(k2),hi(k),hi(k2)];G.w=[(1-f)*(1-m),f*(1-m),(1-f)*m,f*m];r.col=k%2?C.kim:C.kim2;});
  for(let i=0;i<24;i++){const a=TAU*i/24+.07,L=.05+((i*37)%100)/100*.11,k=Math.floor(a/TAU*10)%10;
    const p0=[Math.sin(a)*.254,.502,Math.cos(a)*.216],p1=[Math.sin(a+.11)*.254,.502,Math.cos(a+.11)*.216],p2=[Math.sin(a+.055)*.248,.502-L,Math.cos(a+.055)*.210];
    g.bone(SKIRT[k].ids[2]);const v0=g.vert(p0,[0,0,1],C.kim),v1=g.vert(p1,[0,0,1],C.kim),v2=g.vert(p2,[0,0,1],C.kim);g.i.push(v0,v1,v2)}
  // crests
  const crest=(y,rx,rz,a,size,bn)=>{const p=[Math.sin(a)*rx,y,Math.cos(a)*rz],n=vnorm([Math.sin(a)/rx,0,Math.cos(a)/rz]),X=vnorm(vcross([0,1,0],n)),Y=vcross(n,X);
    g.bone(bn);g.M=new Float32Array([X[0],X[1],X[2],0,Y[0],Y[1],Y[2],0,n[0],n[1],n[2],0,p[0]+n[0]*.007,p[1],p[2]+n[2]*.007,1]);
    crescent(g,size,C.crest);g.M=null;};
  crest(1.400,.148,.098,-1.20,.056,B('chest'));
  crest(1.320,.132,.096,1.35,.040,B('chest'));
  crest(1.380,.145,.098,PI,.072,B('chest'));
  crest(1.150,.124,.094,PI-.5,.048,B('hips'));
  crest(.870,.205,.172,-.55,.056,SKIRT[9].ids[1]);
  crest(.800,.210,.176,2.2,SKIRT[3].ids[1]);
  // sleeves
  for(const c of SLEEVE){g.mat=4;const W=[[.060,.052],[.088,.074],[.094,.078]],R2=[];
    for(let j=0;j<3;j++)R2.push({c:c.pts[j],rx:W[j][0],rz:W[j][1],b:[c.ids[Math.min(j,1)],0,0]});
    g.loft(R2,12,C.kim,false);
    const e=c.pts[2],b2=c.ids[1];g.bone(b2);
    g.loft([{c:[e[0],e[1]+.006,e[2]],rx:.084,rz:.070,b:[b2,0,0]},{c:[e[0],e[1]+.020,e[2]],rx:.058,rz:.048,b:[b2,0,0]}],12,C.kim2,false);}
  return g;}

function buildHeroHead(g,style){
  const B=n=>BI[n];
  const ring=(x,y,z,rx,rz,a,b,t,col,gap)=>({c:[x,y,z],rx,rz,b:[B(a),b?B(b):0,t||0],col,gap:gap||0});
  g.mat=3;g.bone(B('head'));
  const HR=[[1.588,.030,.038,.014],[1.608,.048,.058,.022],[1.632,.064,.076,.018],[1.656,.074,.086,.012],[1.682,.081,.091,.006],[1.706,.085,.095,.002],[1.732,.087,.097,-.002],[1.760,.086,.096,-.006],[1.788,.082,.092,-.010],[1.812,.072,.082,-.014],[1.832,.050,.060,-.016],[1.845,.020,.026,-.018]];
  g.loft(HR.map(q=>ring(0,q[0],q[3],q[1],q[2],'head')),20,C.skin);
  const headR=y=>{for(let i=0;i<HR.length-1;i++)if(y<=HR[i+1][0]){const t=(y-HR[i][0])/(HR[i+1][0]-HR[i][0]);return[lerp(HR[i][1],HR[i+1][1],t),lerp(HR[i][2],HR[i+1][2],t),lerp(HR[i][3],HR[i+1][3],t)]}const L=HR[HR.length-1];return[L[1],L[2],L[3]]};
  const faceN=(a,y)=>{const r=headR(y),nx=Math.sin(a)/r[0],nz=Math.cos(a)/r[1],nl=Math.hypot(nx,nz);return[nx/nl,0,nz/nl]};
  const faceP=(a,y,o)=>{const r=headR(y),n=faceN(a,y);return[Math.sin(a)*r[0]+n[0]*o,y,r[2]+Math.cos(a)*r[1]+n[2]*o]};
  const patch=(a0,y0,da,dy,rot,col,n,o)=>{const sc=1/headR(y0)[0],ids=[],cr=Math.cos(rot),sr=Math.sin(rot);
    for(let i=0;i<n;i++){const t=TAU*i/n,u=Math.cos(t)*da,v=Math.sin(t)*dy,uu=u*cr-v*sr,vv=u*sr+v*cr;
      ids.push(g.vert(faceP(a0+uu*sc,y0+vv,o),faceN(a0+uu*sc,y0+vv),col))}
    const c=g.vert(faceP(a0,y0,o),faceN(a0,y0),col);
    for(let i=0;i<n;i++)g.i.push(c,ids[i],ids[(i+1)%n]);};
  const AE=.498;
  for(const s of[1,-1]){const a0=AE*s;
    g.ball(.086*s,1.696,.004,.010,.026,.017,C.skin,8,4);
    patch(a0,1.702,.0225,.0155,s*-.10,C.lash,14,.0015);
    patch(a0,1.7035,.0205,.0118,s*-.10,hex(0xf7f1eb),14,.0025);
    patch(a0,1.7015,.0120,.0118,s*-.10,C.eye,12,.0035);
    patch(a0,1.7085,.0118,.0060,s*-.10,hex(0x4fae94),10,.0042);
    patch(a0,1.701,.0058,.0078,0,C.eyeD,10,.0045);
    patch(a0-s*.0075,1.7085,.0034,.0032,0,hex(0xffffff),8,.0055);
    patch(a0,1.7130,.0238,.0046,s*-.14,C.lash,10,.0060);
    patch(a0,1.6885,.0185,.0018,s*-.06,C.skin3,8,.0032);
    patch(a0*1.02,1.7480,.0195,.0017,s*-.20,C.hair2,10,.0020);}
  patch(0,1.6745,.0070,.0105,0,C.skin,8,.0015);
  patch(0,1.6405,.0105,.0019,0,C.lash,10,.0021);
  patch(0,1.6360,.0090,.0026,0,hex(0xb07a74),8,.0019);
  patch(0,1.6635,.0100,.0022,0,C.skin3,6,.0022);
  if(style!=='samurai'){ armourHair(g,style); armourWeapon(g,style); return; }
  // hair
  g.mat=1;
  hairDome(g,B);
  const LK=[[-2.72,.011,.95],[-2.34,.017,1.06],[-1.98,.013,.92],[-1.62,.019,1.00],[-1.26,.014,.88],[-.92,.016,.96],[.92,.015,.93],[1.26,.012,.90],[1.62,.018,1.02],[1.98,.012,.94],[2.34,.016,1.05],[2.72,.010,.96]];
  for(const q of LK){const a=q[0],w=q[1],ln=q[2],s=Math.sin(a),c=Math.cos(a),bb=[B('head'),0,0],yy=1.664-(1-ln)*.06;
    const P=[[s*.028,1.834,c*.030],[s*.066,1.796,c*.074],[s*.090,1.740,c*.098],[s*.094,yy,c*.102]];
    g.loft([{c:P[0],rx:w*.7,rz:w*.45,b:bb},{c:P[1],rx:w,rz:w*.62,b:bb},{c:P[2],rx:w*.8,rz:w*.52,b:bb},{c:P[3],rx:w*.18,rz:w*.14,b:bb}],6,Math.abs(a)>2?C.hair2:C.hair);}
  g.ball(0,1.834,-.050,.058,.050,.056,C.hair,12,6);
  g.loft([{c:[0,1.812,-.048],rx:.040,rz:.040,b:[B('head'),0,0]},{c:[0,1.838,-.048],rx:.040,rz:.040,b:[B('head'),0,0]}],10,C.cord,false);
  for(const c of PONY){const n=c.pts.length,R2=[];
    for(let j=0;j<n;j++){const t=j/(n-1),r=.040*Math.pow(1-t,1.25)+.0028;
      R2.push({c:c.pts[j],rx:r*1.15,rz:r*.82,b:[c.ids[Math.min(j,n-2)],c.ids[Math.max(0,Math.min(j-1,n-2))],j>0&&j<n-1?.5:0]})}
    g.loft(R2,7,C.hair);}
  for(const c of BANG){const R2=c.pts.map((p,j)=>({c:p,rx:[.017,.014,.0022][j],rz:[.011,.009,.002][j],b:[c.ids[Math.min(j,1)],0,0]}));g.loft(R2,7,C.hair);}
  for(const c of SIDE){const R2=c.pts.map((p,j)=>({c:p,rx:[.013,.012,.010,.004][j],rz:[.019,.018,.015,.006][j],b:[c.ids[Math.min(j,2)],0,0]}));g.loft(R2,6,C.hair);}
  // katana in the right hand
  g.mat=4;g.bone(B('sword'));const sx=-.176,sy=.87;
  g.box(sx,sy,-.085,.026,.032,.17,C.cord);
  for(let k=0;k<7;k++)g.box(sx,sy,-.158+k*.023,.029,.035,.010,k%2?C.kim3:C.cord);
  g.mat=2;g.M=mTRS([sx,sy,.012],0,1,PI/2);g.cyl(0,0,0,.040,.040,.011,12,C.steelD);g.M=null;
  g.mat=5;
  {const N=13,rings=[],NN=[[-1,0,0],[0,1,0],[1,0,0],[0,-1,0]];
   for(let k=0;k<N;k++){const t=k/(N-1),zc=.028+t*.70,yc=sy+.058*t*t,w=.034-t*.016,th=.0105-t*.0045;
     const c=[[-w,0],[0,th],[w,0],[0,-th]];
     rings.push(c.map((q,qi)=>g.vert([sx+q[0],yc+q[1],zc],NN[qi],C.steel)))}
   for(let k=0;k<N-1;k++)for(let q=0;q<4;q++){const q2=(q+1)%4,a=rings[k][q],b=rings[k][q2],c=rings[k+1][q],d=rings[k+1][q2];g.i.push(a,b,c,b,d,c)}
   const tp=g.vert([sx,sy+.058,.028+.715],[0,1,0],C.steel),L=rings[N-1];
   for(let q=0;q<4;q++)g.i.push(L[q],L[(q+1)%4],tp)}
  g.mat=4;
  g.mat=4;g.bone(B('saya'));g.M=mQ(qeuler(-.42,0,0),[.15,1.04,.06]);
  for(let k=0;k<10;k++){const t=(k+.5)/10;g.box(0,-.045*t*t,.1-t*.84,.03,.045,.09,C.kim2)}g.M=null;
}

/* ---------------- animation ---------------- */
const E={};let hipOff=[0,0,0];
function E_(n,x,y,z){const e=E[n]||(E[n]=[0,0,0]);e[0]+=x;e[1]+=y;e[2]+=z}
const ATK=[
 {dur:.62,k:[[0,{}],[.28,{spine:[.12,-.55,0],chest:[.08,-.6,0],armR:[-1.35,-1.45,0],foreR:[-.55,0,0],handR:[1.6,-.3,0],armL:[-.5,.3,.35],foreL:[-.9,0,0]}],
  [.55,{spine:[.28,.5,0],chest:[.12,.65,0],armR:[-1.45,.85,0],foreR:[-.12,0,0],handR:[1.5,.45,0],armL:[.45,0,.6],foreL:[-.5,0,0]}],
  [.75,{spine:[.25,.62,0],chest:[.1,.7,0],armR:[-1.1,1.15,0],foreR:[-.3,0,0],handR:[1.45,.5,0],armL:[.45,0,.6],foreL:[-.5,0,0]}],[1,{}]]},
 {dur:.58,k:[[0,{}],[.22,{spine:[.15,.7,0],chest:[.08,.65,0],armR:[-1.5,1.3,0],foreR:[-.8,0,0],handR:[1.6,.3,0],armL:[.2,0,.5]}],
  [.52,{spine:[.3,-.5,0],chest:[.1,-.65,0],armR:[-1.4,-1.25,0],foreR:[-.1,0,0],handR:[1.5,-.45,0],armL:[.55,0,.75],foreL:[-.4,0,0]}],
  [.72,{spine:[.25,-.6,0],chest:[.1,-.7,0],armR:[-1.0,-1.5,0],foreR:[-.3,0,0],handR:[1.45,-.5,0],armL:[.5,0,.7]}],[1,{}]]},
 {dur:.78,k:[[0,{}],[.38,{spine:[-.25,-.15,0],chest:[-.3,0,0],armR:[-2.85,.1,.15],foreR:[-.85,0,0],handR:[.85,0,0],armL:[-2.6,-.25,-.35],foreL:[-1.1,0,0]}],
  [.58,{spine:[.6,.1,0],chest:[.32,.05,0],armR:[-.75,.15,.1],foreR:[-.15,0,0],handR:[1.55,0,0],armL:[-.75,-.45,-.2],foreL:[-.55,0,0]}],
  [.78,{spine:[.65,.1,0],chest:[.35,.05,0],armR:[-.35,.15,.1],foreR:[-.1,0,0],handR:[1.5,0,0],armL:[-.4,-.3,0],foreL:[-.5,0,0]}],[1,{}]]}];
function samplePose(k,t,out){
  let i=0;while(i<k.length-2&&t>k[i+1][0])i++;
  const a=k[i],b=k[i+1],u=smooth((t-a[0])/((b[0]-a[0])||1));
  const keys=new Set(Object.keys(a[1]).concat(Object.keys(b[1])));
  keys.forEach(key=>{out[key]={from:a[1][key],to:b[1][key],u}});
  return out}

function buildPose(h,time){
  for(const n in E){E[n][0]=E[n][1]=E[n][2]=0}
  hipOff=[0,0,0];
  const sp=h.speed,run=smooth((sp-2.4)/3.4),mv=smooth(sp/1.2),ph=h.phase,s=Math.sin(ph),c=Math.cos(ph);
  const idle=1-mv,br=Math.sin(time*1.7);
  E_('spine',.02+.012*br*idle,0,.025*idle);E_('chest',.015*br,0,0);
  E_('head',.02*idle,.08*Math.sin(time*.37)*idle,-.03*idle);E_('hips',0,0,-.035*idle);
  E_('thighR',-.06*idle,-.12*idle,-.02);E_('shinR',.12*idle,0,0);E_('thighL',0,.1*idle,.055);E_('footR',-.06*idle,0,0);
  E_('armL',.06,0,.13+.015*br);E_('foreL',-.22,0,0);E_('armR',.02,0,-.15-.015*br);E_('foreR',-.3,0,0);E_('handR',.85,0,0);
  hipOff[1]+=-.012*idle+.004*br*idle;hipOff[0]+=.025*idle;
  if(mv>.001){
    const w=mv,St=lerp(.32,.46,run),duty=lerp(.63,.46,run),liftH=lerp(.085,.19,run);
    const p0=((h.phase/TAU)%1+1)%1,legs=[['L',1,0],['R',-1,.5]],ft=[];let stDz=0,stN=0;
    for(const leg of legs){const n=leg[0],sx=leg[1],off=leg[2],t=(p0+off)%1;let dz,y,pt;
      if(t<duty){const u=t/duty;dz=St-2*St*u;y=0;pt=lerp(-.20,.40,smooth((u-.60)/.40));stDz+=dz;stN++}
      else{const u=(t-duty)/(1-duty);dz=-St+2*St*smooth(u);y=liftH*Math.sin(PI*u);pt=lerp(.40,-.20,smooth(u/.45))}
      ft.push({n,sx,dz,y,pt,st:t<duty});}
    const bob=.10+Math.sqrt(Math.max(.06,.870*.870-Math.pow(stN?stDz/stN:0,2))),flr=.888-lerp(.04,.05,run);
    const hy=lerp(Math.max(bob,flr),Math.max(.930,flr),run*.55),hipY=(hy-.98)*w;
    hipOff[1]+=hipY;
    for(const f of ft){const L1=.44,L2=.44,ay=(.10+f.y-(.98+hipY)),az=f.dz;
      let d=Math.hypot(ay,az);d=Math.min(Math.max(d,.12),L1+L2-.012);
      const line=Math.atan2(-az,-ay),beta=Math.acos(clamp((L1*L1+d*d-L2*L2)/(2*L1*d),-1,1));
      const th=line-beta,kn=PI-Math.acos(clamp((L1*L1+L2*L2-d*d)/(2*L1*L2),-1,1));
      E_('thigh'+f.n,th*w,0,f.sx*(f.st?.03:.01)*w);E_('shin'+f.n,kn*w,0,0);
      E_('foot'+f.n,(-(th+kn)+f.pt)*w,0,0);
      if(f.st)hipOff[0]+=f.sx*.020*w;}
    E_('hips',0,.100*s*w,.055*c*w);E_('spine',lerp(.06,.22,run)*w,-.10*s*w,-.02*c*w);
    E_('chest',.06*run*w,-.13*s*w,0);E_('head',-.16*run*w,.14*s*w,0);
    const sw=s*w;
    E_('armL',(sw*.62*(1-run)+(.34+sw*.22)*run)*w,0,.10*run*w);E_('foreL',(-.22*(1-run)-.42*run)*w,0,0);
    E_('armR',(-sw*.40*(1-run)+(.30-sw*.16)*run)*w,0,-.13*run*w);E_('foreR',(-.10-.22*run)*w,0,0);E_('handR',(.30+.30*run)*w,0,0);}
  E_('spine',h.accLean*.5,0,h.turnLean*.5);E_('hips',h.accLean*.3,0,h.turnLean*.5);
  if(h.atk){
    const a=ATK[h.atk.i%ATK.length],t=clamp(h.atk.t/a.dur,0,1),o=samplePose(a.k,t,{}),base={};
    for(const key in o){base[key]=(E[key]||[0,0,0]).slice();const f0=o[key].from||base[key],t0=o[key].to||base[key];
      E[key]=E[key]||[0,0,0];for(let d=0;d<3;d++)E[key][d]=lerp(f0[d],t0[d],o[key].u);}
    const f=Math.sin(t*PI)*(1-mv*.7);
    E_('thighL',-.75*f,0,.08*f);E_('shinL',.95*f,0,0);E_('thighR',.35*f,0,-.1*f);E_('shinR',.55*f,0,0);
    E_('footL',-.2*f,0,0);hipOff[1]-=.17*f;}
  if(h.dodge>0){const t=1-h.dodge/.38,
    push=Math.sin(clamp(t/.20,0,1)*PI),step=Math.sin(clamp((t-.08)/.60,0,1)*PI),plant=Math.sin(clamp((t-.58)/.42,0,1)*PI);
    hipOff[1]+=.05*step-.09*plant;
    E_('spine',.26*step+.10*plant-.05*push,0,0);E_('chest',.10*step,0,0);E_('head',-.16*step,0,0);
    E_('thighL',-.92*step-.18*push+.08*plant,0,.05*step);E_('shinL',.50*step+.30*push+.62*plant,0,0);
    E_('footL',-.12*step,0,0);
    E_('thighR',.52*step-.50*push-.08*plant,0,-.04*step);E_('shinR',.28*step+.65*push+.40*plant,0,0);
    E_('armL',-.30*step+.22*push,0,.20*step);E_('armR',-.40*step+.26*push,0,-.20*step);
    E_('foreL',-.30*step,0,0);E_('foreR',-.26*step,0,0);}
  if(h.hurt>0){const f=Math.sin(clamp(h.hurt/.35,0,1)*PI);E_('spine',-.28*f,0,0);E_('head',-.2*f,0,0);}
  if(h.dead){const fall=smooth((h.deadT||0)/.9);
    E_('spine',.3*fall,0,0);E_('thighL',-.9*fall,0,0);E_('shinL',1.6*fall,0,0);
    E_('thighR',-.6*fall,0,0);E_('shinR',1.4*fall,0,0);hipOff[1]-=.72*fall;}
}

/* ---------------- spring chains (hair, sleeves, skirt) ---------------- */
let springReset=true,springPrev=null;
const COLL=[['head',[0,.1,-.01],.118],['chest',[0,.06,0],.16],['spine',[0,.02,0],.15],['hips',[0,-.02,0],.16],
  ['thighL',[0,-.16,0],.11],['thighR',[0,-.16,0],.11],['thighL',[0,-.36,0],.11],['thighR',[0,-.36,0],.11]];
let lagX=0,lagY=0,lagZ=0,lastHX=null,lastHZ=null,swayT=0;
function springs(h,dt,WQ,WP,CH){
  // secondary motion: hair, sleeves and skirt trail behind the body. Rest
  // positions come from the bind pose; a smoothed velocity lag is added on top,
  // scaled up along each chain, so it reads as weight without ever going wild.
  const vx=lastHX===null?0:(h.x-lastHX)/Math.max(dt,1e-4), vz=lastHZ===null?0:(h.z-lastHZ)/Math.max(dt,1e-4);
  lastHX=h.x; lastHZ=h.z; swayT+=dt;
  const k=1-Math.exp(-7*Math.max(dt,1e-4));
  lagX=lerp(lagX,-vx*0.055,k); lagZ=lerp(lagZ,-vz*0.055,k);
  lagY=lerp(lagY,0,k);
  lagX=clamp(lagX,-0.22,0.22); lagZ=clamp(lagZ,-0.22,0.22);
  const lead={};
  for(const c of CH){
    const p=WQ[c.par],pp=WP[c.par];
    let rest=c.pts.map(q=>vadd(pp,qrot(p,vsub(q,BN[c.par].bind))));
    if(c.follow){const g=c.follow;c.x=g.x.map((v,i)=>vadd(v,[0,0,0]));}
    else{
      const n=rest.length,dir=c.pts===SKIRT[0].pts?0:1;
      c.x=rest.map((q,i)=>{
        const t=n>1?i/(n-1):0, w=t*t;
        const sway=Math.sin(swayT*1.6+i*0.7)*0.006*t;
        return [q[0]+lagX*w+sway, q[1]+lagY*w, q[2]+lagZ*w+sway*0.6];
      });
    }
    lead[c.ids[0]]=1;
  }
  for(const c of CH){
    let pq=WQ[c.par];
    for(let i=0;i<c.ids.length;i++){
      const b=c.ids[i],bd=qrot(pq,vsub(c.pts[i+1],c.pts[i])),dir=vsub(c.x[i+1],c.x[i]);
      const q=qmul(qfromto(bd,dir),pq);
      WQ[b]=q;WP[b]=c.x[i].slice();pq=q;}
  }
}

/* ---------------- assembly + per-frame pose ---------------- */
const QUAT=new THREE.Quaternion(), EU=new THREE.Euler();
const NOSPRING=/nospring/.test(location.search);
function create(opts){
  const style=(opts&&opts.style)||'samurai';
  const HAIRC={saber:[0xe8d29a,0xd4bb7d],gilgamesh:[0x3a2a20,0x241a14],alexander:[0x4a3220,0x33220f]};
  const hc=HAIRC[style], keepHair=hc?[C.hair,C.hair2]:null;
  if(hc){C.hair=hex(hc[0]);C.hair2=hex(hc[1]);}
  const CH=CHAINS[style]||CHAINS.samurai;
  const g=buildHeroGeo(style);buildHeroHead(g,style);
  if(keepHair){C.hair=keepHair[0];C.hair2=keepHair[1];}
  const geo=toGeometry(g);
  const mat=new THREE.MeshToonMaterial({vertexColors:true,gradientMap:RAMP});
  const bones=BN.map(b=>{const bn=new THREE.Bone();bn.name=b.name;return bn});
  BN.forEach((b,i)=>{if(b.p>=0)bones[b.p].add(bones[i])});
  BN.forEach((b,i)=>{const par=b.p>=0?BN[b.p].bind:[0,0,0];
    bones[i].position.set(b.bind[0]-par[0],b.bind[1]-par[1],b.bind[2]-par[2])});
  const root=new THREE.Group();
  const mesh=new THREE.SkinnedMesh(geo,mat);
  mesh.castShadow=false;mesh.receiveShadow=false;mesh.frustumCulled=false;
  root.add(mesh);mesh.add(bones[0]);
  mesh.updateMatrixWorld(true);
  const skel=new THREE.Skeleton(bones);
  mesh.bind(skel);
  // ink outline: the same skinned shell, pushed out along its own normals
  const omat=new THREE.MeshBasicMaterial({color:0x0a0a12,side:THREE.BackSide});
  omat.onBeforeCompile=s=>{s.vertexShader='attribute float aOut;\n'+s.vertexShader.replace('#include <begin_vertex>',
    '#include <begin_vertex>\n\ttransformed += objectNormal * 0.010;\n\ttransformed *= aOut;')};
  const outline=new THREE.SkinnedMesh(geo,omat);
  outline.frustumCulled=false;
  root.add(outline);outline.bind(skel,mesh.bindMatrix);
  const WQ=BN.map(()=>[0,0,0,1]),WP=BN.map(()=>[0,0,0]);
  const API={
    root,mesh,outline,bones,skeleton:skel,
    reset(){springReset=true},
    pose(h,dt,time){
      buildPose(h,time);
      const rootQ=qeuler(0,h.yaw+PI,0),rootP=[h.x,h.y+(h.bobY||0),h.z];  // this game's forward is -Z
      for(let i=0;i<BN.length;i++){
        const b=BN[i];if(b.spring&&!NOSPRING)continue;
        const e=E[b.name],q=e?qeuler(e[0],e[1],e[2]):[0,0,0,1];
        if(b.p<0){WQ[i]=qmul(rootQ,q);WP[i]=vadd(rootP,qrot(rootQ,vadd(b.bind,hipOff)))}
        else{const p=b.p;WQ[i]=qmul(WQ[p],q);WP[i]=vadd(WP[p],qrot(WQ[p],vsub(b.bind,BN[p].bind)))}}
      if(!NOSPRING)springs(h,dt,WQ,WP,CH);
      for(let i=0;i<BN.length;i++){
        const b=BN[i],bone=bones[i];
        if(b.p<0){bone.quaternion.set(WQ[i][0],WQ[i][1],WQ[i][2],WQ[i][3]);
          bone.position.set(WP[i][0],WP[i][1],WP[i][2])}
        else{const pq=qinv(WQ[b.p]),lq=qmul(pq,WQ[i]);
          bone.quaternion.set(lq[0],lq[1],lq[2],lq[3]);
          const lp=qrot(pq,vsub(WP[i],WP[b.p]));
          bone.position.set(lp[0],lp[1],lp[2])}}
    },
    handWorld(){const b=bones[BI.handR];return new THREE.Vector3(WP[BI.handR][0],WP[BI.handR][1],WP[BI.handR][2])}
  };
  return API;
}
window.ANIME_HERO={create,BONES:BN};


/* ---------------- the armoured heroes: Saber, Gilgamesh, Alexander ---------------- */
const ARMOUR={
  saber:{plate:hex(0xdfe9f5),plate2:hex(0x9fb2c8),cloth:hex(0x2a56b8),trim:hex(0xc9a86a),
    boot:hex(0x2b3040),cape:hex(0xeef2f7),cape2:hex(0xd6dde7),blade:hex(0xeaf4ff),guard:hex(0xd8b25a),len:1.06,broad:1.0},
  gilgamesh:{plate:hex(0xe8bc46),plate2:hex(0xa8822a),cloth:hex(0x7a1f2a),trim:hex(0xffe08a),
    boot:hex(0x3a2a22),cape:hex(0xa8232e),cape2:hex(0x7d1822),blade:hex(0xfff0b8),guard:hex(0xffd166),len:1.00,broad:1.04},
  alexander:{plate:hex(0xc98a4b),plate2:hex(0x8d5a2e),cloth:hex(0xa8332e),trim:hex(0xe0c070),
    boot:hex(0x3a2a1c),cape:hex(0xa8332e),cape2:hex(0x86241f),blade:hex(0xdfe8f2),guard:hex(0xd8b25a),len:0.66,broad:1.09}
};

function buildArmouredGeo(style){
  const A=ARMOUR[style]||ARMOUR.saber, g=new Geo(), B=n=>BI[n];
  const ring=(x,y,z,rx,rz,a,b,t,col,gap)=>({c:[x,y,z],rx,rz,b:[B(a),b?B(b):0,t||0],col,gap:gap||0});
  const W=A.broad;
  // torso: plate over a dark under-layer
  g.mat=4;
  g.loft([ring(0,.985,0,.118*W,.086,'hips',null,0,A.cloth),
          ring(0,1.06,0,.112*W,.082,'hips','spine',.5,A.cloth),
          ring(0,1.16,0,.104*W,.076,'spine','chest',.5,A.cloth),
          ring(0,1.24,0,.118*W,.082,'spine','chest',.6,A.plate),
          ring(0,1.34,0,.132*W,.086,'chest',null,0,A.plate),
          ring(0,1.42,0,.140*W,.086,'chest',null,0,A.plate),
          ring(0,1.472,0,.082,.060,'chest','neck',.4,A.plate)],18,A.plate);
  // neck and head skin
  g.loft([ring(0,1.44,.006,.044,.043,'chest','neck',.5,C.skin),
          ring(0,1.535,.010,.038,.040,'neck','head',.6,C.skin),
          ring(0,1.578,.012,.036,.039,'head')],12,C.skin);
  // collar of the under-cloth
  g.loft([ring(0,1.452,0,.092,.070,'chest','neck',.4,A.cloth),
          ring(0,1.492,0,.076,.058,'neck','head',.5,A.cloth)],16,A.cloth,false);
  // chest crest in metal
  {const bn=B('chest'),n=[0,0,1],X=vnorm(vcross([0,1,0],n)),Y=vcross(n,X);
   g.bone(bn);
   g.M=new Float32Array([X[0],X[1],X[2],0,Y[0],Y[1],Y[2],0,n[0],n[1],n[2],0,0,1.335,.098,1]);
   crescent(g,.062,A.trim);g.M=null;}
  // belt
  g.bone(B('hips'));
  g.loft([ring(0,1.012,0,.126*W,.092,'hips'),ring(0,1.052,0,.122*W,.090,'hips','spine',.4)],18,A.trim);
  // pauldrons
  for(const s of[1,-1]){
    const A_='clav'+(s>0?'L':'R');
    g.bone(B(A_));
    g.ball(.135*s,1.455,.004,.098,.072,.098,A.plate,12,6);
    g.ball(.150*s,1.408,.004,.086,.048,.086,A.plate2,10,5);
    g.ball(.128*s,1.500,.004,.052,.030,.052,A.trim,10,4);
  }
  // arms: plate upper, vambrace forearm, bare hands
  for(const s of[1,-1]){
    const S=s>0?'L':'R',A_='arm'+S,E='fore'+S,H='hand'+S;
    g.bone(B(A_),B('clav'+S),.3);
    g.loft([ring(.150*s,1.462,0,.056,.060,A_),ring(.160*s,1.36,0,.058,.062,A_),ring(.166*s,1.25,0,.050,.055,A_,E,.5),ring(.170*s,1.17,0,.044,.048,E)],12,A.plate);
    g.bone(B(E),B(A_),.4);
    g.loft([ring(.172*s,1.16,0,.048,.050,E),ring(.176*s,1.05,0,.044,.046,E),ring(.180*s,.96,0,.036,.038,E,H,.4)],12,A.plate2);
    g.bone(B(H));g.ball(.182*s,.905,.004,.024,.050,.032,C.skin,10,5);
  }
  // legs: cloth thigh, plate greave, boot
  for(const s of[1,-1]){
    const S=s>0?'L':'R',T='thigh'+S,SH='shin'+S,F='foot'+S;
    g.bone(B(T));
    g.loft([ring(.090*s,1.00,0,.076,.086,T),ring(.094*s,.80,0,.078,.088,T),ring(.096*s,.62,0,.078,.088,T,SH,.35),ring(.098*s,.50,0,.078,.088,T,SH,.8)],14,A.cloth);
    g.bone(B(T));
    g.loft([ring(.096*s,.700,0,.086,.096,T),ring(.098*s,.620,0,.088,.098,T,SH,.3),
            ring(.100*s,.545,0,.086,.096,T,SH,.7)],14,A.plate);
    g.loft([ring(.100*s,.552,0,.088,.098,T,SH,.7),ring(.101*s,.520,0,.086,.096,T,SH,.85)],14,A.trim,false);
    g.bone(B(SH),B(T),.3);
    g.loft([ring(.100*s,.50,0,.074,.082,SH),ring(.102*s,.34,0,.066,.074,SH),ring(.104*s,.19,0,.046,.054,SH),ring(.104*s,.12,0,.040,.046,SH,F,.3)],12,A.plate);
    g.bone(B(F));
    g.loft([ring(.104*s,.115,.002,.042,.048,F),ring(.104*s,.070,.006,.046,.056,F),ring(.104*s,.030,.030,.046,.062,F),ring(.104*s,.016,.072,.038,.042,F)],10,A.boot);
    g.box(.104*s,.004,.040,.076,.010,.216,A.boot);
  }
  // armour skirt hanging from the belt, with a metal hem
  g.bone(B('hips'));
  g.loft([{c:[0,1.00,0],rx:.130*W,rz:.098,b:[B('hips'),0,0]},
          {c:[0,.88,0],rx:.150*W,rz:.113,b:[B('hips'),0,0]},
          {c:[0,.76,0],rx:.166*W,rz:.124,b:[B('hips'),0,0]},
          {c:[0,.66,0],rx:.176*W,rz:.131,b:[B('hips'),0,0]}],22,A.plate,false);
  g.loft([{c:[0,.663,0],rx:.177*W,rz:.132,b:[B('hips'),0,0]},
          {c:[0,.630,0],rx:.178*W,rz:.133,b:[B('hips'),0,0]}],22,A.trim,false);
  // vertical plate seams
  for(let i=0;i<10;i++){const a=TAU*i/10;
    g.bone(B('hips'));
    g.loft([{c:[Math.sin(a)*.140*W,.99,Math.cos(a)*.106],rx:.008,rz:.008,b:[B('hips'),0,0]},
            {c:[Math.sin(a)*.160*W,.76,Math.cos(a)*.120],rx:.010,rz:.010,b:[B('hips'),0,0]}],5,A.plate2,false);}
  // cape: three panels bound to the cape chains (no ink shell: they are thin)
  g.mat=5;
  for(const c of CAPE){
    const n=c.pts.length,P=[],N=[],Wid=[],BNS=[];
    for(let j=0;j<n;j++){P.push(c.pts[j]);N.push([0,0,1]);Wid.push(.105+j*.045);
      BNS.push([c.ids[Math.min(j,n-2)],c.ids[Math.max(0,Math.min(j-1,n-2))],j>0&&j<n-1?.5:0]);}
    // the visible side of a hanging cape faces away from the key light, so the
    // toon ramp would drop it to near black: lift the base colour instead
    ribbon(g,P,N,Wid,CAPE.indexOf(c)%2?A.cape2:A.cape,i=>BNS[i]);
  }
  g.mat=4;
  // a short mantle over the shoulders
  g.bone(B('chest'));
  g.loft([ring(0,1.470,0,.150*W,.100,'chest',null,0,A.cape),ring(0,1.395,0,.168*W,.116,'chest',null,0,A.cape),
          ring(0,1.30,0,.176*W,.122,'chest',null,0,A.cape2)],20,A.cape,false);
  return g;
}

function armourHair(g,style){
  const A=ARMOUR[style]||ARMOUR.saber;
  const B=n=>BI[n];
  g.mat=1;
  hairDome(g,B);
  const LK=[[-2.72,.011,.95],[-2.34,.017,1.06],[-1.98,.013,.92],[-1.62,.019,1.00],[-1.26,.014,.88],[-.92,.016,.96],[.92,.015,.93],[1.26,.012,.90],[1.62,.018,1.02],[1.98,.012,.94],[2.34,.016,1.05],[2.72,.010,.96]];
  for(const q of LK){const a=q[0],w=q[1],ln=q[2],s=Math.sin(a),c=Math.cos(a),bb=[B('head'),0,0],yy=1.664-(1-ln)*.06;
    const P=[[s*.028,1.834,c*.030],[s*.066,1.796,c*.074],[s*.090,1.740,c*.098],[s*.094,yy,c*.102]];
    g.loft([{c:P[0],rx:w*.7,rz:w*.45,b:bb},{c:P[1],rx:w,rz:w*.62,b:bb},{c:P[2],rx:w*.8,rz:w*.52,b:bb},{c:P[3],rx:w*.18,rz:w*.14,b:bb}],6,Math.abs(a)>2?C.hair2:C.hair);}
  for(const c of BANG){const R2=c.pts.map((p,j)=>({c:p,rx:[.017,.014,.0022][j],rz:[.011,.009,.002][j],b:[c.ids[Math.min(j,1)],0,0]}));g.loft(R2,7,C.hair);}
  for(const c of SIDE){const R2=c.pts.map((p,j)=>({c:p,rx:[.013,.012,.010,.004][j],rz:[.019,.018,.015,.006][j],b:[c.ids[Math.min(j,2)],0,0]}));g.loft(R2,6,C.hair);}
  const bb=[B('head'),0,0];
  if(style==='saber'){
    // a braided bun at the back of the crown
    g.ball(0,1.800,-.088,.062,.056,.058,C.hair,12,6);
    g.loft([{c:[0,1.760,-.086],rx:.040,rz:.040,b:bb},{c:[0,1.800,-.090],rx:.052,rz:.050,b:bb},{c:[0,1.836,-.070],rx:.036,rz:.034,b:bb}],12,C.hair);
    g.loft([{c:[0,1.792,-.088],rx:.058,rz:.056,b:bb},{c:[0,1.800,-.090],rx:.058,rz:.056,b:bb}],12,A.trim,false);
  } else if(style==='gilgamesh'){
    // tall swept hair
    for(let k=0;k<7;k++){const a=(k-3)*0.34,s=Math.sin(a),c=Math.cos(a),h=1.98+Math.abs(3-k)*0.02;
      g.loft([{c:[s*.030,1.860,c*.030],rx:.028,rz:.024,b:bb},
              {c:[s*.052,1.910,c*.048],rx:.024,rz:.020,b:bb},
              {c:[s*.066,h,c*.058],rx:.010,rz:.009,b:bb}],7,C.hair);}
    g.ball(0,1.845,-.060,.070,.062,.064,C.hair2,12,6);
  } else {
    // cropped, swept back
    g.ball(0,1.800,-.055,.070,.058,.062,C.hair2,12,6);
    for(let k=0;k<4;k++){const s=(k-1.5)*0.045;
      g.loft([{c:[s*.6,1.826,-.040],rx:.030,rz:.026,b:bb},{c:[s,1.812,-.092],rx:.026,rz:.022,b:bb},{c:[s*1.2,1.786,-.120],rx:.010,rz:.009,b:bb}],6,C.hair);}
  }
}

function armourWeapon(g,style){
  const A=ARMOUR[style]||ARMOUR.saber;
  const B=n=>BI[n];
  g.mat=4;g.bone(B('sword'));
  const sx=-.176, sy=.87, L=A.len;
  // grip and pommel
  g.box(sx,sy,-.075,.026,.032,.15,A.cloth);
  g.ball(sx,sy,-.152,.030,.030,.022,A.trim,10,4);
  // crossguard
  g.mat=2;
  g.box(sx,sy,.012,.150,.020,.030,A.guard);
  g.ball(sx,sy,.012,.026,.028,.026,A.guard,10,4);
  // straight blade (thin: no ink shell)
  g.mat=5;
  {const N=12,rings=[],NN=[[-1,0,0],[0,1,0],[1,0,0],[0,-1,0]];
   for(let k=0;k<N;k++){const t=k/(N-1),zc=.030+t*L,yc=sy,w=.040-t*.012,th=.011-t*.004;
     const c=[[-w,0],[0,th],[w,0],[0,-th]];
     rings.push(c.map((q,qi)=>g.vert([sx+q[0],yc+q[1],zc],NN[qi],A.blade)))}
   for(let k=0;k<N-1;k++)for(let q=0;q<4;q++){const q2=(q+1)%4,a=rings[k][q],b=rings[k][q2],c=rings[k+1][q],d=rings[k+1][q2];g.i.push(a,b,c,b,d,c)}
   const tp=g.vert([sx,sy,.030+L+.07],[0,1,0],A.blade),Lr=rings[N-1];
   for(let q=0;q<4;q++)g.i.push(Lr[q],Lr[(q+1)%4],tp)}
  g.mat=4;
}

})();
export const createAnimeHero=window.ANIME_HERO.create;
export const createAnimeHeroStyled=(style)=>window.ANIME_HERO.create({style});
