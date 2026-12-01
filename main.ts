import{readFileSync,readdirSync,writeFileSync,mkdirSync}from'node:fs';
import{join}from'node:path';
const err=c=>({e:c});
const isE=v=>v!==null&&typeof v=='object'&&typeof v.e=='string';
const fin=x=>Number.isFinite(x)?x:err('#NUM!');
const NT=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const toN=v=>{
 if(typeof v=='number')return v;
 if(v===null)return 0;
 if(isE(v))return v;
 if(typeof v=='boolean')return v?1:0;
 const m=NT.exec(v);
 return m?m[2]?+m[1]/100:+m[1]:err('#VALUE!');
};
const toT=v=>{
 if(typeof v=='string')return v;
 if(v===null)return'';
 if(isE(v))return v;
 if(typeof v=='boolean')return v?'TRUE':'FALSE';
 return v===0?'0':String(Number(v.toPrecision(15)));
};
const toB=v=>{
 if(typeof v=='boolean')return v;
 if(isE(v))return v;
 if(v===null)return false;
 if(typeof v=='number')return v!==0;
 const u=v.toUpperCase();
 return u=='TRUE'?true:u=='FALSE'?false:err('#VALUE!');
};
const rk=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const order=(a,b)=>{
 if(a===null||b===null){
  if(a===null&&b===null)return 0;
  if(a===null)a=typeof b=='number'?0:typeof b=='string'?'':false;else b=typeof a=='number'?0:typeof a=='string'?'':false;
 }
 const x=rk(a),y=rk(b);
 if(x!==y)return x<y?-1:1;
 if(x===1){const s=a.toLowerCase(),t=b.toLowerCase();return s<t?-1:s>t?1:0}
 return a<b?-1:a>b?1:0;
};
const same=(a,b)=>a!==null&&b!==null&&!isE(a)&&!isE(b)&&rk(a)===rk(b);
const dfc=(y,m,d)=>{y-=m<=2?1:0;const e=Math.floor(y/400),o=y-e*400;return e*146097+o*365+Math.floor(o/4)-Math.floor(o/100)+Math.floor((153*(m+(m>2?-3:9))+2)/5)+d-1-719468};
const cfd=z=>{z+=719468;const e=Math.floor(z/146097),q=z-e*146097,o=Math.floor((q-Math.floor(q/1460)+Math.floor(q/36524)-Math.floor(q/146096))/365),y=q-(365*o+Math.floor(o/4)-Math.floor(o/100)),p=Math.floor((5*y+2)/153),d=y-Math.floor((153*p+2)/5)+1,m=p+(p<10?3:-9);return[o+e*400+(m<=2?1:0),m,d]};
const EP=dfc(1899,12,30);
const AST=new Map();
const TR=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const rc=s=>[s.charCodeAt(0)-64,+s.slice(1)];
function tok(s){
 const o=[];let a=0;TR.lastIndex=0;
 while(a<s.length){
  if(/^\s*$/.test(s.slice(a)))break;
  TR.lastIndex=a;
  const m=TR.exec(s);
  if(!m)throw 0;
  a=TR.lastIndex;
  o.push(m[1]!==undefined?['n',+m[1]]:m[2]!==undefined?['s',m[2].slice(1,-1).replaceAll('""','"')]:m[3]!==undefined?['r',m[3].replaceAll('$','')]:m[4]!==undefined?['w',m[4].toUpperCase()]:['o',m[5]]);
 }
 return o;
}
function parse(s){
 const T=tok(s);let i=0;
 const is=v=>T[i]!==undefined&&T[i][0]=='o'&&T[i][1]==v;
 const ex=v=>{if(!is(v))throw 0;i++};
 const bin=(nx,ops)=>()=>{let a=nx();while(T[i]!==undefined&&T[i][0]=='o'&&ops.includes(T[i][1])){const o=T[i++][1];a=['b',o,a,nx()]}return a};
 const prim=()=>{
  const t=T[i++];if(t===undefined)throw 0;
  if(t[0]=='n'||t[0]=='s')return['l',t[1]];
  if(t[0]=='r'){const p=t[1].split(':');const A=rc(p[0]);if(p.length<2)return['c',A[0],A[1]];const B=rc(p[1]);return['g',Math.min(A[0],B[0]),Math.min(A[1],B[1]),Math.max(A[0],B[0]),Math.max(A[1],B[1])]}
  if(t[0]=='w'){
   if(is('(')){i++;const a=[];if(!is(')')){a.push(cmp());while(is(',')){i++;a.push(cmp())}}ex(')');return['f',t[1],a]}
   if(t[1]=='TRUE')return['l',true];
   if(t[1]=='FALSE')return['l',false];
   return['m',t[1]];
  }
  if(t[1]=='('){const e=cmp();ex(')');return e}
  throw 0;
 };
 const un=()=>{if(is('-')||is('+')){const o=T[i++][1];return['u',o,un()]}return prim()};
 const pc=()=>{let a=un();while(is('%')){i++;a=['p',a]}return a};
 const pw=bin(pc,['^']),pr=bin(pw,['*','/']),sm=bin(pr,['+','-']),cc=bin(sm,['&']),cmp=bin(cc,['=','<>','<','>','<=','>=']);
 const t=cmp();if(i<T.length)throw 0;return t;
}
const walk=(n,cb)=>{cb(n);if(n[0]=='b'){walk(n[2],cb);walk(n[3],cb)}else if(n[0]=='u')walk(n[2],cb);else if(n[0]=='p')walk(n[1],cb);else if(n[0]=='f')for(const a of n[2])walk(a,cb)};
const constOf=s=>{if(s[0]==="'")return s.slice(1);if(s=='TRUE')return true;if(s=='FALSE')return false;if(/^-?\d+(\.\d+)?$/.test(s))return+s;return s};
function makeSheet(cells){
 const at=new Map();
 for(const cl of cells){
  const f=cl.content[0]=='=';
  let ast=null;
  if(f){const s=cl.content.slice(1);ast=AST.get(s);if(ast===undefined){ast=parse(s);AST.set(s,ast)}}
  at.set(cl.r*32+cl.c,{c:cl.c,r:cl.r,f,ast,v:f?undefined:constOf(cl.content)});
 }
 const fs=[...at.values()].filter(x=>x.f);
 const deps=new Map();
 for(const x of fs){
  const out=new Set();
  walk(x.ast,n=>{
   if(n[0]=='c'){const g=at.get(n[2]*32+n[1]);if(g&&g.f)out.add(g)}
   else if(n[0]=='g'){for(const g of fs)if(g.c>=n[1]&&g.c<=n[3]&&g.r>=n[2]&&g.r<=n[4])out.add(g)}
  });
  deps.set(x,[...out]);
 }
 const circ=new Set();
 for(const x of fs){
  const seen=new Set([x]),st=[x];
  let hit=false;
  while(st.length&&!hit){
   const w=st.pop();
   for(const d of deps.get(w)){
    if(d===x){hit=true;break}
    if(!seen.has(d)){seen.add(d);st.push(d)}
   }
  }
  if(hit)circ.add(x);
 }
 const res=v=>v===null?0:v===undefined?err('#VALUE!'):v;
 const cellVal=(c,r)=>{
  const x=at.get(r*32+c);
  if(x===undefined)return null;
  if(!x.f)return x.v;
  if(circ.has(x))return err('#CIRC!');
  if(x.v===undefined)x.v=res(evaluate(x.ast));
  return x.v;
 };
 const rect=n=>n[0]=='g'?[n[1],n[2],n[3],n[4]]:n[0]=='c'?[n[1],n[2],n[1],n[2]]:null;
 const clist=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(cellVal(c,r));return o};
 const lookup=(v,L,t)=>{let f=-1;for(let k=0;k<L.length;k++){const x=L[k];if(!same(x,v))continue;const o=order(x,v);if(t===0){if(o===0)return k}else if(t===1?o<=0:o>=0)f=k;else break}return f};
 const nums=args=>{const o=[];for(const a of args){const q=rect(a);if(q!==null){for(const v of clist(q)){if(isE(v))return v;if(typeof v=='number')o.push(v)}}else{const v=toN(evaluate(a));if(isE(v))return v;o.push(v)}}return o};
 const side=(a,l)=>{if(a.length<1||a.length>2)return err('#VALUE!');const t=toT(evaluate(a[0]));if(isE(t))return t;let n=1;if(a.length===2){n=toN(evaluate(a[1]));if(isE(n))return n;n=Math.trunc(n)}if(n<0)return err('#VALUE!');return l?t.slice(0,n):n===0?'':t.slice(-n)};
 const part=(a,k)=>{if(a.length!==1)return err('#VALUE!');let n=toN(evaluate(a[0]));if(isE(n))return n;n=Math.floor(n);return n<61||n>2958465?err('#NUM!'):cfd(n+EP)[k]};
 const F={
  SUM:a=>{const x=nums(a);if(isE(x))return x;let s=0;for(const v of x)s+=v;return fin(s)},
  AVERAGE:a=>{const x=nums(a);if(isE(x))return x;if(!x.length)return err('#DIV/0!');let s=0;for(const v of x)s+=v;return fin(s/x.length)},
  MIN:a=>{const x=nums(a);if(isE(x))return x;let m=x.length?x[0]:0;for(const v of x)if(v<m)m=v;return m},
  MAX:a=>{const x=nums(a);if(isE(x))return x;let m=x.length?x[0]:0;for(const v of x)if(v>m)m=v;return m},
  COUNT:a=>{let n=0;for(const g of a){const q=rect(g);if(q!==null){for(const v of clist(q))if(typeof v=='number')n++}else{const v=evaluate(g);if(typeof v=='number')n++;else if(typeof v=='boolean')n++;else if(typeof v=='string'&&!isE(toN(v)))n++}}return n},
  IF:a=>{if(a.length<2||a.length>3)return err('#VALUE!');const c=toB(evaluate(a[0]));if(isE(c))return c;return c?evaluate(a[1]):a.length===3?evaluate(a[2]):false},
  VLOOKUP:a=>{if(a.length<3||a.length>4)return err('#VALUE!');const v=evaluate(a[0]);if(isE(v))return v;if(v===null)return err('#N/A');const q=rect(a[1]);if(q===null)return err('#VALUE!');let col=toN(evaluate(a[2]));if(isE(col))return col;col=Math.trunc(col);let ap=true;if(a.length===4){ap=toB(evaluate(a[3]));if(isE(ap))return ap}if(col<1)return err('#VALUE!');if(col>q[2]-q[0]+1)return err('#REF!');const k=lookup(v,clist([q[0],q[1],q[0],q[3]]),ap?1:0);return k<0?err('#N/A'):cellVal(q[0]+col-1,q[1]+k)},
  INDEX:a=>{if(a.length<2||a.length>3)return err('#VALUE!');const q=rect(a[0]);if(q===null)return err('#VALUE!');let row=toN(evaluate(a[1]));if(isE(row))return row;row=Math.trunc(row);let col=1;if(a.length===3){col=toN(evaluate(a[2]));if(isE(col))return col;col=Math.trunc(col)}else if(q[1]===q[3]&&q[2]>q[0]){col=row;row=1}if(row<1||col<1)return err('#VALUE!');if(row>q[3]-q[1]+1||col>q[2]-q[0]+1)return err('#REF!');return cellVal(q[0]+col-1,q[1]+row-1)},
  MATCH:a=>{if(a.length<2||a.length>3)return err('#VALUE!');const v=evaluate(a[0]);if(isE(v))return v;if(v===null)return err('#N/A');const q=rect(a[1]);if(q===null)return err('#VALUE!');let t=1;if(a.length===3){t=toN(evaluate(a[2]));if(isE(t))return t;t=Math.sign(Math.trunc(t))}if(q[1]!==q[3]&&q[0]!==q[2])return err('#N/A');const k=lookup(v,clist(q),t);return k<0?err('#N/A'):k+1},
  CONCAT:a=>{let s='';for(const g of a){const q=rect(g);const vs=q!==null?clist(q):[evaluate(g)];for(const v of vs){const t=toT(v);if(isE(t))return t;s+=t}}return s},
  LEFT:a=>side(a,true),
  RIGHT:a=>side(a,false),
  LEN:a=>{if(a.length!==1)return err('#VALUE!');const t=toT(evaluate(a[0]));return isE(t)?t:t.length},
  DATE:a=>{if(a.length!==3)return err('#VALUE!');const p=[];for(const g of a){const v=toN(evaluate(g));if(isE(v))return v;p.push(Math.trunc(v))}if(p[0]<1900||p[0]>9999)return err('#NUM!');const mo=p[0]*12+p[1]-1,yy=Math.floor(mo/12),s=dfc(yy,mo-yy*12+1,1)+p[2]-1-EP;return s<61||s>2958465?err('#NUM!'):s},
  YEAR:a=>part(a,0),
  MONTH:a=>part(a,1),
  DAY:a=>part(a,2)
 };
 function evaluate(n){
  switch(n[0]){
   case'l':return n[1];
   case'c':return cellVal(n[1],n[2]);
   case'g':return err('#VALUE!');
   case'm':return err('#NAME?');
   case'u':{const v=evaluate(n[2]);if(n[1]==='+')return v;const x=toN(v);return isE(x)?x:x===0?0:-x}
   case'p':{const x=toN(evaluate(n[1]));return isE(x)?x:x/100}
   case'f':{return Object.hasOwn(F,n[1])?F[n[1]](n[2]):err('#NAME?')}
   case'b':return bin(n[1],evaluate(n[2]),evaluate(n[3]));
  }
 }
 function bin(op,a,b){
  if(op==='&'){const s=toT(a);if(isE(s))return s;const t=toT(b);return isE(t)?t:s+t}
  if(op==='='||op==='<>'||op==='<'||op==='>'||op==='<='||op==='>='){if(isE(a))return a;if(isE(b))return b;const o=order(a,b);return op==='='?o===0:op==='<>'?o!==0:op==='<'?o<0:op==='>'?o>0:op==='<='?o<=0:o>=0}
  const x=toN(a);if(isE(x))return x;const y=toN(b);if(isE(y))return y;
  if(op==='+')return fin(x+y);
  if(op==='-')return fin(x-y);
  if(op==='*')return fin(x*y);
  if(op==='/')return y===0?err('#DIV/0!'):fin(x/y);
  if(x===0&&y===0)return err('#NUM!');
  if(x===0&&y<0)return err('#DIV/0!');
  const p=Math.pow(x,y);
  return Number.isNaN(p)?err('#NUM!'):fin(p);
 }
 return cellVal;
}
const fmt=v=>isE(v)?v.e:typeof v=='boolean'?v?'TRUE':'FALSE':typeof v=='string'?JSON.stringify(v):v===null?'0':String(v===0?0:v);
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(const id of readdirSync(I).sort()){
 const cells=[];
 for(const line of readFileSync(join(I,id,'workbook.txt'),'utf8').split('\n')){
  if(line==='')continue;
  const t=line.indexOf('\t'),m=/^([A-Z])([1-9]\d{0,2})$/.exec(line.slice(0,t));
  cells.push({c:m[1].charCodeAt(0)-64,r:+m[2],content:line.slice(t+1),ref:m[0]});
 }
 const val=makeSheet(cells);
 mkdirSync(join(O,id),{recursive:true});
 writeFileSync(join(O,id,'values.txt'),cells.filter(x=>x.content[0]==='=').map(x=>x.ref+'\t'+fmt(val(x.c,x.r))+'\n').join(''));
}
