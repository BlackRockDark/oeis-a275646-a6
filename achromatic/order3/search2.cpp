/* Exhaustive search for proper complete 29-colourings of the 7-cube carried to themselves by g = (123)(456), with the fixed classes given.
   Used for k = 2. It accepts configurations with k = 5 too, one per line; search5.cpp is the same search for a long binary stream of them.
   Terms: V = 128 vertices, bit i-1 of v is coordinate i. g has 8 fixed vertices and 40 vertex orbits of size 3 ("free orbits"). The k
   classes that g carries to themselves ("fixed classes") hold the 8 fixed vertices and e free orbits. The other 29-k classes form
   m = (29-k)/3 triples C, gC, ggC; a "block" is one representative C, and it has at most one vertex in a free orbit. A class of 4
   vertices ("tight") has exactly one neighbour in each other class. x = 40-e-4m: at most x blocks are not tight, and they use at most
   5x free orbits ("big"). The search branches on an undecided free orbit: it lies in one of the tight blocks still possible, or it is
   big. At a leaf the big orbits are split into blocks and the whole colouring is tested from the definition.
   PROPER = 1 forbids edges inside a class; use 1. Solutions are printed as lines starting with SOL.
   Usage: ./search2 PROPER CONFIGS PART NPARTS DONEFILE
   CONFIGS: lines "k e F1 ... Fk", each class as 32 hexadecimal digits. The configurations with number = PART mod NPARTS are searched; each
   finished one adds a line to DONEFILE and is skipped when the program is started again.
   Build: c++ -O3 -march=native -std=c++17 -o search2 search2.cpp     (needs AVX-512 with BW, VL, VPOPCNTDQ, and BMI2)
   With -DCONTROL the neighbours of the 128 vertices are read from the file named by the environment variable GRAPH (see controls/). */
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;typedef unsigned __int128 B;typedef unsigned long long u64;typedef vector<int> VI;
#define PC __builtin_popcountll
#define CT __builtin_ctzll
static int pc(B x){return PC((u64)x)+PC((u64)(x>>64));}
B bit(int v){return (B)1<<v;}B nb1[128];int lowb(B s){return (u64)s?CT((u64)s):64+CT((u64)(s>>64));}
int g(int v){int r=v&64;for(int c=0;c<2;c++){int t=v>>(3*c)&7;r|=(((t<<1)|(t>>2))&7)<<(3*c);}return r;}
B img(B s){B r=0;while(s){int v=lowb(s);s&=s-1;r|=bit(g(v));}return r;}
B nb(B s){B r=0;while(s){int v=lowb(s);s&=s-1;r|=nb1[v];}return r;}
struct Bl{B s[3],n;unsigned char nl[84];u64 o,p1,p2;/* p1+2*p2 = number of neighbours of the block in each orbit */};const int O=40;B V[40][3],VO[40];int proper;long nodes=0,leaves=0,sols=0,fullsols=0;vector<Bl>ch;vector<B>F;int m;
void test(const vector<B>&bl){int col[128];memset(col,-1,sizeof col);int k=0;for(B f:F){for(int x=0;x<128;x++)if(f>>x&1){if(col[x]>=0)return;col[x]=k;}k++;}for(B s:bl){for(int r=0;r<3;r++){for(int x=0;x<128;x++)if(s>>x&1){if(col[x]>=0)return;col[x]=k;}k++;s=img(s);}}
 if(k!=29)return;set<pair<int,int>>P;int in=0;for(int x=0;x<128;x++){if(col[x]<0)return;for(B y1=nb1[x];y1;y1&=y1-1){int y=lowb(y1);if(x<y){if(col[x]==col[y])in++;else P.insert({min(col[x],col[y]),max(col[x],col[y])});}}}
 if(P.size()!=406||(proper&&in))return;sols++;if(!in)fullsols++;if(sols<200||!in){printf("SOL inner %d :",in);for(int x=0;x<128;x++)printf(" %d",col[x]);puts("");fflush(stdout);}}
void split(u64 rest,int b,vector<B>&bl,vector<int>&sz){int need=0;for(int s:sz)need+=max(0,5-s);if(need+5*(b-(int)sz.size())>PC(rest))return;
 if(!rest){if((int)sz.size()==b){vector<B>a;for(auto&t:ch)a.push_back(t.s[0]);for(B s:bl)a.push_back(s);test(a);}return;}
 int x=CT(rest);u64 r=rest&(rest-1);for(size_t i=0;i<sz.size();i++)for(int k=0;k<3;k++){B o=bl[i];if(proper&&(nb(o)&V[x][k]))continue;bool ok=true;for(auto&t:ch){B n=t.n;for(int q=0;q<3&&ok;q++){if(pc(n&(o|V[x][k]))>1)ok=false;n=img(n);}if(!ok)break;}if(!ok)continue;bl[i]=o|V[x][k];sz[i]++;split(r,b,bl,sz);sz[i]--;bl[i]=o;}
 if((int)sz.size()<b){bl.push_back(V[x][0]);sz.push_back(1);split(r,b,bl,sz);bl.pop_back();sz.pop_back();}}
template<int W>struct Lv{alignas(64) u64 cp[W*64][W];alignas(64) u64 has[64][W];const Bl*t[W*64];int nv=(W+7)/8;bool lazy=false;vector<char>okr;alignas(64) u64 cd0[W];int n;};
alignas(64) static u64 vb[128][1024];
template<int W>void row(const Lv<W>&A,int q);
static Lv<1024>*LT;static Lv<64> L64[12];static Lv<16> L16[24];static Lv<4> L4[40];static Lv<1> L1[60];
template<int W,int V>void shrink(const Lv<W>&A,const u64*cd,Lv<V>&N,u64*nd){static int id[V*64],wz[W];int k=0,nw=0;for(int w=0;w<W;w++)if(cd[w]){wz[nw++]=w;for(u64 s=cd[w];s;s&=s-1)id[k++]=w*64+CT(s);}memset(N.has,0,sizeof N.has);memset(nd,0,8*V);
 N.lazy=false;N.nv=(k+511)/512;for(int i=0;i<k;i++){row(A,id[i]);N.t[i]=A.t[id[i]];nd[i>>6]|=1ull<<(i&63);for(u64 s=N.t[i]->o;s;s&=s-1)N.has[CT(s)][i>>6]|=1ull<<(i&63);
  const u64*r=A.cp[id[i]];u64 acc=0;int fill=0,o=0;for(int j=0;j<nw;j++){int w=wz[j];u64 x=_pext_u64(r[w],cd[w]);int m=PC(cd[w]);acc|=x<<fill;if(fill+m>=64){N.cp[i][o++]=acc;acc=fill?x>>(64-fill):0;fill=fill+m-64;}else fill+=m;}
  if(o<V){N.cp[i][o++]=acc;while(o<V)N.cp[i][o++]=0;}}}
int maxB,maxN; // maxN = 3x: a tight class has exactly one neighbour in every class, so at most 3x in the big ones
static inline bool over(const Bl&t,u64 b){int k=PC(t.p1&b)+2*PC(t.p2&b);return k>maxN||(k<maxN&&PC(b)==maxB);}
/* c_i(y) = edge orbits between orbit y and the fixed class F_i (bit planes cp3[i]); a tight block has exactly one such edge orbit for every i,
   and at least m-x blocks are tight, so the big orbits have at most cmax[i] = (all edge orbits from F_i to the blocks)-(m-x) */
int nF,cmax[8];u64 cpl[8][3];
static inline bool bad(u64 b){if(PC(b)>maxB)return true;for(int i=0;i<nF;i++)if(PC(cpl[i][0]&b)+2*PC(cpl[i][1]&b)+4*PC(cpl[i][2]&b)>cmax[i])return true;
 if(PC(b)==maxB)for(int i=0;i<nF;i++)if(PC(cpl[i][0]&b)+2*PC(cpl[i][1]&b)+4*PC(cpl[i][2]&b)!=cmax[i])return true; /* 5x big orbits: exactly x blocks of 5 orbits, all others tight, so equality */
 return false;}
void setF(u64 fo,int x){nF=F.size();for(int i=0;i<nF;i++){cpl[i][0]=cpl[i][1]=cpl[i][2]=0;int s=0;for(int y=0;y<O;y++)if(!(fo>>y&1)){int k=pc(nb(V[y][0])&F[i]);s+=k;for(int q=0;q<3;q++)if(k>>q&1)cpl[i][q]|=1ull<<y;}cmax[i]=s-(m-x);}}
static inline bool overch(u64 b){for(auto&t:ch)if(over(t,b))return true;return false;}
template<int W>void rec(const Lv<W>&A,const u64*cd,u64 und,u64 big,int d);
template<int W>void go(const Lv<W>&A,const u64*cd,int cnt,u64 und,u64 big,int d){
 if constexpr(W>1){if(cnt<=64){alignas(64) u64 nd[1];shrink<W,1>(A,cd,L1[d],nd);rec<1>(L1[d],nd,und,big,d);return;}}
 if constexpr(W>4){if(cnt<=256){alignas(64) u64 nd[4];shrink<W,4>(A,cd,L4[d],nd);rec<4>(L4[d],nd,und,big,d);return;}}
 if constexpr(W>16){if(cnt<=1024){alignas(64) u64 nd[16];shrink<W,16>(A,cd,L16[d],nd);rec<16>(L16[d],nd,und,big,d);return;}}
 if constexpr(W>64){if(cnt<=4096){alignas(64) u64 nd[64];shrink<W,64>(A,cd,L64[d],nd);rec<64>(L64[d],nd,und,big,d);return;}}
 rec<W>(A,cd,und,big,d);}
template<int W>void rec(const Lv<W>&A,const u64*cd,u64 und,u64 big,int d){alignas(64) u64 c[W];memcpy(c,cd,8*W);
 while(1){nodes++;int bx=-1;u64 z=0;
  if constexpr(W==1){alignas(64) unsigned char q[64];__m512i cc=_mm512_set1_epi64(c[0]);for(int i=0;i<64;i+=8)_mm_storel_epi64((__m128i*)(q+i),_mm512_cvtepi64_epi8(_mm512_popcnt_epi64(_mm512_and_si512(cc,_mm512_load_si512((const void*)&A.has[i][0])))));
   __m512i v=_mm512_load_si512(q);z=_mm512_testn_epi8_mask(v,v)&und;u64 r=und&~z;if(r){int mn=255;__m512i y=_mm512_mask_blend_epi8(r,_mm512_set1_epi8(-1),v);__m256i m2=_mm256_min_epu8(_mm512_castsi512_si256(y),_mm512_extracti64x4_epi64(y,1));__m128i h=_mm_min_epu8(_mm256_castsi256_si128(m2),_mm256_extracti128_si256(m2,1));h=_mm_min_epu8(h,_mm_srli_si128(h,8));h=_mm_min_epu8(h,_mm_srli_si128(h,4));h=_mm_min_epu8(h,_mm_srli_si128(h,2));h=_mm_min_epu8(h,_mm_srli_si128(h,1));mn=_mm_cvtsi128_si32(h)&255;bx=CT(_mm512_cmpeq_epi8_mask(y,_mm512_set1_epi8((char)mn)));}}
  else{int bc=1<<30;for(u64 s=und;s;s&=s-1){int x=CT(s),r=0;if constexpr(W<16){for(int w=0;w<W;w++)r+=PC(c[w]&A.has[x][w]);}else{__m512i s5=_mm512_setzero_si512();for(int k=0;k<A.nv;k++)s5=_mm512_add_epi64(s5,_mm512_popcnt_epi64(_mm512_and_si512(_mm512_load_si512(c+8*k),_mm512_load_si512(A.has[x]+8*k))));r=_mm512_reduce_add_epi64(s5);}if(!r)z|=1ull<<x;else if(r<bc)bc=r,bx=x;}}
  big|=z;und&=~z;if(bad(big)||(z&&overch(big)))return;
  if(!und){int b=m-(int)ch.size();if(b<0||PC(big)<5*b||(b==0&&big))return;leaves++;vector<B>bl;vector<int>sz;split(big,b,bl,sz);return;}
  for(int w=0;w<W;w++)for(u64 s=c[w]&A.has[bx][w];s;s&=s-1){int q=w*64+CT(s);if(over(*A.t[q],big))continue;alignas(64) u64 nd[W];int cnt=0;if(W>1)row(A,q);if constexpr(W<16){for(int k=0;k<W;k++){nd[k]=c[k]&A.cp[q][k];cnt+=PC(nd[k]);}}
    else{__m512i s5=_mm512_setzero_si512();for(int k=0;k<A.nv;k++){__m512i x=_mm512_and_si512(_mm512_load_si512(c+8*k),_mm512_load_si512(A.cp[q]+8*k));_mm512_store_si512(nd+8*k,x);s5=_mm512_add_epi64(s5,_mm512_popcnt_epi64(x));}for(int k=8*A.nv;k<W;k++)nd[k]=0;cnt=_mm512_reduce_add_epi64(s5);}
    if constexpr(W>1){nodes++;u64 zz=big;for(u64 y=und&~A.t[q]->o;y;y&=y-1){int x=CT(y);const u64*h=A.has[x];bool r=false;if constexpr(W<16){u64 q2=0;for(int k=0;k<W;k++)q2|=nd[k]&h[k];r=q2;}else for(int k=0;k<A.nv&&!r;k++)r=_mm512_test_epi64_mask(_mm512_load_si512(nd+8*k),_mm512_load_si512(h+8*k));if(!r){zz|=1ull<<x;if(PC(zz)>maxB)break;}}if(bad(zz)||over(*A.t[q],zz)||overch(zz))continue;}ch.push_back(*A.t[q]);go<W>(A,nd,cnt,und&~A.t[q]->o,big,d+1);ch.pop_back();}
  big|=1ull<<bx;und&=~(1ull<<bx);if(bad(big)||overch(big))return;for(int w=0;w<W;w++)c[w]&=~A.has[bx][w];}}
// rows by bit-sliced "exactly one" counts, computed when first needed; vb[v] = candidates of the root whose representative contains v
template<int W>void row(const Lv<W>&A,int i){Lv<W>&L=const_cast<Lv<W>&>(A);if(!L.lazy||L.okr[i])return;L.okr[i]=1;u64*r=L.cp[i];if(W<=64)memset(r,0,8*W);const u64*h[4];int k=0;for(u64 s=L.t[i]->o;s;s&=s-1)h[k++]=L.has[CT(s)];const unsigned char*nl=L.t[i]->nl;
 if constexpr(W>=16){int nv=(L.n+511)/512;for(int w=0;w<nv;w++){__m512i res=_mm512_andnot_si512(_mm512_or_si512(_mm512_or_si512(_mm512_load_si512(h[0]+8*w),_mm512_load_si512(h[1]+8*w)),_mm512_or_si512(_mm512_load_si512(h[2]+8*w),_mm512_load_si512(h[3]+8*w))),_mm512_load_si512(L.cd0+8*w));
   for(int q=0;q<3;q++){__m512i a=_mm512_setzero_si512(),b=a;for(int s=28*q;s<28*q+28;s++){__m512i p=_mm512_load_si512(vb[nl[s]]+8*w);b=_mm512_ternarylogic_epi64(b,a,p,0xF8);a=_mm512_or_si512(a,p);}res=_mm512_and_si512(res,_mm512_andnot_si512(b,a));}
   _mm512_store_si512(r+8*w,res);}}
 else for(int w=0;w<W;w++){u64 res=L.cd0[w]&~(h[0][w]|h[1][w]|h[2][w]|h[3][w]);for(int q=0;q<3;q++){u64 a=0,b=0;for(int s=28*q;s<28*q+28;s++){u64 p=vb[nl[s]][w];b|=a&p;a|=p;}res&=a&~b;}r[w]=res;}}
template<int W>void fill(Lv<W>&L,const vector<const Bl*>&c0,u64*cd){int n=c0.size(),nw=(n+63)/64;L.lazy=true;L.nv=(n+511)/512;L.n=n;L.okr.assign(n,0);for(int v=0;v<128;v++)memset(vb[v],0,64*((n+511)/512));memset(cd,0,8*W);for(int x=0;x<O;x++)memset(L.has[x],0,8*W);
 for(int i=0;i<n;i++){L.t[i]=c0[i];cd[i>>6]|=1ull<<(i&63);for(u64 s=c0[i]->o;s;s&=s-1)L.has[CT(s)][i>>6]|=1ull<<(i&63);for(B s=c0[i]->s[0];s;s&=s-1)vb[lowb(s)][i>>6]|=1ull<<(i&63);}memcpy(L.cd0,cd,8*W);}
int main(int c,char**v){proper=atoi(v[1]);int part=atoi(v[3]),np=atoi(v[4]);LT=new(aligned_alloc(64,(sizeof(Lv<1024>)+63)/64*64))Lv<1024>;memset(LT->cp,0,sizeof LT->cp);
 
#ifdef CONTROL
 {ifstream gr(getenv("GRAPH"));for(int v=0;v<128;v++)for(int b=0;b<7;b++){int y;gr>>y;nb1[v]|=bit(y);}}
#else
 for(int v=0;v<128;v++)for(int b=0;b<7;b++)nb1[v]|=bit(v^(1<<b));
#endif
 VI rep;vector<int>oo(128,-1);for(int x=0;x<128;x++)if(g(x)!=x&&oo[x]<0){oo[x]=oo[g(x)]=oo[g(g(x))]=rep.size();rep.push_back(x);}
 for(int i=0;i<O;i++){int x=rep[i];VO[i]=0;for(int k=0;k<3;k++){V[i][k]=bit(x);VO[i]|=bit(x);x=g(x);}}
 vector<Bl>T;for(int a=0;a<O;a++)for(int b=a+1;b<O;b++)for(int sb=0;sb<3;sb++){B s2=V[a][0]|V[b][sb];B n2=nb(s2);if(pc(n2)!=14||(n2&s2))continue;for(int c=b+1;c<O;c++)for(int sc=0;sc<3;sc++){B s3=s2|V[c][sc];B n3=nb(s3);if(pc(n3)!=21||(n3&s3))continue;for(int d=c+1;d<O;d++)for(int sd=0;sd<3;sd++){B s=s3|V[d][sd],n=nb(s);if(pc(n)!=28||(n&s))continue;Bl q;q.s[0]=s;q.s[1]=img(s);q.s[2]=img(q.s[1]);q.n=n;q.o=1ull<<a|1ull<<b|1ull<<c|1ull<<d;if(pc(n&q.s[1])!=1||pc(n&q.s[2])!=1)continue;{int z=0;B y=n;for(int r=0;r<3;r++){for(B w=y;w;w&=w-1)q.nl[z++]=lowb(w);y=img(y);}}q.p1=q.p2=0;for(int i=0;i<O;i++){int k=pc(n&VO[i]);if(k&1)q.p1|=1ull<<i;if(k&2)q.p2|=1ull<<i;}T.push_back(q);}}}
 int nT=T.size(),wT=(nT+63)/64;vector<vector<u64>>tn(128,vector<u64>(wT)),to(O,vector<u64>(wT));for(int i=0;i<nT;i++){for(B s=T[i].n;s;s&=s-1)tn[lowb(s)][i>>6]|=1ull<<(i&63);for(u64 s=T[i].o;s;s&=s-1)to[CT(s)][i>>6]|=1ull<<(i&63);}
 set<long>done;{ifstream f(v[5]);long i;string l;while(getline(f,l))if(sscanf(l.c_str(),"%ld",&i)==1&&l.back()=='.')done.insert(i);}FILE*df=fopen(v[5],"a");fprintf(stderr,"tight blocks %d, already done %zu\n",nT,done.size());
 ifstream f(v[2]);string line;long idx=-1;double t0=clock();long nd=0;while(getline(f,line)){idx++;if(idx%np!=part||done.count(idx))continue;istringstream is(line);int K,e;is>>K>>e;F.assign(K,0);for(auto&x:F){string h;is>>h;for(char ch:h)x=x<<4|(ch<='9'?ch-'0':ch-'a'+10);}
  m=(29-K)/3;maxB=5*(40-e-4*m);maxN=3*(40-e-4*m);B all=0;for(B x:F)all|=x;u64 fo=0;for(int j=0;j<O;j++)if(all&VO[j])fo|=1ull<<j;if(PC(fo)!=e||maxB<0){puts("bad configuration");return 3;}
  setF(fo,40-e-4*m);static vector<u64>ok,a,b;ok.assign(wT,~0ull);for(u64 s=fo;s;s&=s-1){auto&p=to[CT(s)];for(int w=0;w<wT;w++)ok[w]&=~p[w];}for(B x:F){a.assign(wT,0);b.assign(wT,0);for(B s=x;s;s&=s-1){auto&p=tn[lowb(s)];for(int w=0;w<wT;w++){b[w]|=a[w]&p[w];a[w]|=p[w];}}for(int w=0;w<wT;w++)ok[w]&=a[w]&~b[w];}
  vector<const Bl*>c0;for(int w=0;w<wT;w++)for(u64 s=ok[w];s;s&=s-1){int i=w*64+CT(s);if(i<nT)c0.push_back(&T[i]);}
  int n=c0.size();u64 und=((1ull<<O)-1)&~fo;long n0=nodes,l0=leaves,s0=sols,f0=fullsols;double t1=clock();ch.clear();
  if(n>1024*64){puts("overflow");exit(2);}
  // quick check: orbits in no candidate must be big
  u64 z=und;for(auto t:c0)z&=~t->o;if(!bad(z)){
   if(n>4096){alignas(64) static u64 cd[1024];fill<1024>(*LT,c0,cd);go<1024>(*LT,cd,n,und,0,0);}
   else{alignas(64) static u64 cd[64];static Lv<64> R;fill<64>(R,c0,cd);go<64>(R,cd,n,und,0,0);}}
  fprintf(df,"%ld cand %d nodes %ld leaves %ld sols %ld proper %ld sec %.2f .\n",idx,n,nodes-n0,leaves-l0,sols-s0,fullsols-f0,(clock()-t1)/CLOCKS_PER_SEC);nd++;if(n>4096||nd%200==0)fflush(df);}
 fclose(df);printf("part %d/%d finished: configs %ld nodes %ld leaves %ld sols %ld proper %ld sec %.0f\n",part,np,nd,nodes,leaves,sols,fullsols,(clock()-t0)/CLOCKS_PER_SEC);}
