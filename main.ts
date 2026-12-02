import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const E=c=>({e:c}),[D,V,R,N,A,U,C]=['#DIV/0!','#VALUE!','#REF!','#NAME?','#N/A','#NUM!','#CIRC!'].map(E);
const isE=v=>v?.e!==undefined,at=s=>[s.charCodeAt(0)-64,+s.slice(1)],fl=Math.floor,fin=x=>isFinite(x)?x:U;
let m;
const NUM_RE=/^\s*([+-]?\d*\.?\d+)(%?)\s*$/;
const toNum=v=>typeof v=='number'?v:v==null?0:isE(v)?v:typeof v=='boolean'?+v:(m=NUM_RE.exec(v))?m[2]?+m[1]/100:+m[1]:V;
const numText=n=>''+Number(n.toPrecision(15));
const toText=v=>typeof v=='string'?v:v==null?'':isE(v)?v:typeof v=='boolean'?v?'TRUE':'FALSE':numText(v);
const toBool=v=>typeof v=='boolean'?v:isE(v)?v:v==null?false:typeof v=='number'?!!v:(v=v.toUpperCase())=='TRUE'?true:v=='FALSE'?false:V;
const rank=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const z=(v,w)=>v==null?(typeof w=='number'?0:typeof w=='string'?'':false):v;
const order=(a,b)=>{a=z(a,b);b=z(b,a);const x=rank(a),y=rank(b);if(x!=y)return x<y?-1:1;if(x==1)a=a.toLowerCase(),b=b.toLowerCase();return a<b?-1:a>b?1:0;};
const TOK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?\d+(?::\$?[A-Z]\$?\d+)?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const parse=(src,nm)=>{const ts=[];let i=0;TOK.lastIndex=0;while(TOK.lastIndex<src.length&&(m=TOK.exec(src)))ts.push(m);
const op=v=>ts[i]&&ts[i][5]==v;
const bin=(n,o)=>()=>{let a=n();while(ts[i]&&o.includes(ts[i][5]))a=['b',ts[i++][5],a,n()];return a;};
const prim=()=>{const t=ts[i++];if(t[1])return['l',+t[1]];if(t[2])return['l',t[2].slice(1,-1)];
if(t[3]){const p=t[3].replaceAll('$','').split(':').map(at),a=p[0],b=p[1]||a;for(let r=a[1];r<=b[1];r++)for(let c=a[0];c<=b[0];c++)nm.push(r*32+c);return['g',a[0],a[1],b[0],b[1],p[1]?0:1];}
if(t[4]){const w=t[4].toUpperCase();if(op('(')){i++;const a=[];while(!op(')')){a.push(cmp());if(op(','))i++;else break;}i++;return['f',w,a];}return['l',w=='TRUE'?true:w=='FALSE'?false:N];}
const e=cmp();i++;return e;};
const un=()=>op('-')?(i++,['b','-',['l',0],un()]):prim();
const pct=()=>{let a=un();while(op('%'))a=['b','/',a,['l',100]],i++;return a;};
let cmp=pct;for(const o of[['^'],['*','/'],['+','-'],['&'],['=','<>','<','>','<=','>=']])cmp=bin(cmp,o);return cmp();};
const workbook=text=>{const cells=new Map(),refs=[];
for(const line of text.split('\n')){if(!line)continue;const[ref,s]=line.split('\t'),[c,r]=at(ref),x={};if(s[0]=='='){const nm=[];x.ast=parse(s.slice(1),nm);x.nm=nm;refs.push(ref);}else x.v=s[0]=="'"?s.slice(1):s=='TRUE'?true:s=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;cells.set(r*32+c,x);}
const deps=new Map();for(const[k,x]of cells)if(x.ast)deps.set(k,x.nm.filter(q=>cells.get(q)?.ast));
const reach=(s,t,seen=new Set())=>{for(const w of deps.get(s)){if(w==t)return 1;if(!seen.has(w)){seen.add(w);if(reach(w,t,seen))return 1;}}return 0;};
const circ=new Set([...deps.keys()].filter(k=>reach(k,k)));
const get=(c,r)=>{const k=r*32+c,x=cells.get(k);if(!x||!x.ast)return x?x.v:null;if(circ.has(k))return C;if(x.v==null)x.v=ev(x.ast)??0;return x.v;};
const cellsOf=n=>{const o=[];for(let r=n[2];r<=n[4];r++)for(let c=n[1];c<=n[3];c++)o.push(get(c,r));return o;};
const numbers=a=>{const o=[];for(const n of a)for(const v of n[0]=='g'?cellsOf(n):[toNum(ev(n))]){if(isE(v))return v;if(typeof v=='number')o.push(v);}return o;};
const lookup=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x==null||isE(x)||rank(x)!=rank(v))continue;const o=order(x,v);if(t==0){if(o==0)return k;}else if(t==1?o<=0:o>=0)f=k;else break;}return f;};
const W=n=>(m=toNum(ev(n)),isE(m)?m:Math.trunc(m));
const agg=(a,f)=>{const x=numbers(a);return isE(x)?x:f(x);};
const sum=x=>x.reduce((s,v)=>s+v,0);
const F={SUM:a=>agg(a,x=>fin(sum(x))),AVERAGE:a=>agg(a,x=>x.length?fin(sum(x)/x.length):D),MIN:a=>agg(a,x=>x.length?Math.min(...x):0),MAX:a=>agg(a,x=>x.length?Math.max(...x):0),
COUNT:a=>{let n=0;for(const x of a){if(x[0]=='g'){for(const v of cellsOf(x))if(typeof v=='number')n++;}else{const v=ev(x);n+=v==null||isE(v)?0:typeof v=='string'?!isE(toNum(v)):1;}}return n;},
IF:a=>{const c=toBool(ev(a[0]));if(isE(c))return c;return c?ev(a[1]):a.length==3?ev(a[2]):false;},
VLOOKUP:a=>{const v=ev(a[0]),q=a[1],col=W(a[2]),ap=a.length==4?toBool(ev(a[3])):true;if(col<1)return V;if(col>q[3]-q[1]+1)return R;const k=lookup(v,cellsOf([0,q[1],q[2],q[1],q[4]]),ap?1:0);if(k<0)return A;return get(q[1]+col-1,q[2]+k);},
INDEX:a=>{const q=a[0];let row=W(a[1]);if(isE(row))return row;let col=1;if(a.length==3)col=W(a[2]);else if(q[2]==q[4]&&q[3]>q[1]){col=row;row=1;}if(row<1||col<1)return V;if(row>q[4]-q[2]+1||col>q[3]-q[1]+1)return R;return get(q[1]+col-1,q[2]+row-1);},
MATCH:a=>{const v=ev(a[0]),q=a[1];let t=1;if(a.length==3)t=Math.sign(W(a[2]));const k=lookup(v,cellsOf(q),t);return k<0?A:k+1;},
CONCAT:a=>{let s='';for(const x of a)for(const v of x[0]=='g'?cellsOf(x):[ev(x)]){const t=toText(v);if(isE(t))return t;s+=t;}return s;},
LEFT:a=>side(a,1),RIGHT:a=>side(a,0),
LEN:a=>{const t=toText(ev(a[0]));return isE(t)?t:t.length;},
DATE:a=>{const p=a.map(W);if(p[0]<1900||p[0]>9999)return U;const s=Date.UTC(p[0],p[1]-1,p[2])/864e5+25569;return s>=61&&s<=2958465?s:U;},
YEAR:a=>part(a,0),MONTH:a=>part(a,1),DAY:a=>part(a,2),};
const side=(a,left)=>{const t=toText(ev(a[0]));if(isE(t))return t;const n=a.length==2?W(a[1]):1;if(n<0)return V;return left?t.slice(0,n):n==0?'':t.slice(-n);};
const part=(a,k)=>{const n=toNum(ev(a[0]));if(isE(n))return n;const mo=fl(n);if(mo<61||mo>2958465)return U;const d=new Date((mo-25569)*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k];};
const ev=n=>{const k=n[0];if(k=='l')return n[1];if(k=='g')return n[5]?get(n[1],n[2]):V;if(k=='f')return F[n[1]]?F[n[1]](n[2]):N;return bin(n[1],ev(n[2]),ev(n[3]));};
const bin=(op,a,b)=>{if(op=='&'){const s=toText(a);if(isE(s))return s;const t=toText(b);return isE(t)?t:s+t;}
if('=<>'.includes(op[0])){if(isE(a))return a;if(isE(b))return b;const o=order(a,b);return{'=':o==0,'<>':o!=0,'<':o<0,'>':o>0,'<=':o<=0,'>=':o>=0}[op];}
const x=toNum(a);if(isE(x))return x;const y=toNum(b);if(isE(y))return y;
if(op=='/')return y==0?D:fin(x/y);
if(op=='^'){if(x==0&&y==0)return U;if(x==0&&y<0)return D;const p=x**y;return p!=p?U:fin(p);}
return fin(op=='+'?x+y:op=='-'?x-y:x*y);};
const fmt=v=>isE(v)?v.e:typeof v=='boolean'?v?'TRUE':'FALSE':typeof v=='string'?JSON.stringify(v):''+v;
return refs.map(ref=>ref+'\t'+fmt(get(at(ref)[0],at(ref)[1]))+'\n').join('');
};
for(const id of readdirSync(I)){const o=O+'/'+id;mkdirSync(o,{recursive:true});writeFileSync(o+'/values.txt',workbook(readFileSync(I+'/'+id+'/workbook.txt','utf8')));}
