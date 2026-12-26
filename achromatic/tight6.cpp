/* Search for complete colourings of the 6-cube with 19 colours; this program found the proper one in partition6.txt.
   It lists complete 19-colourings with edges inside classes allowed, each with its number of such edges ("inner"); inner 0 means proper.
   Usage: ./tight6 list | ./tight6 run CASE_FROM CASE_TO      (cases 0 to 1045)
   Build: c++ -O3 -march=native -std=c++17 -o tight6 tight6.cpp      (x86-64 with BMI2; needs a C++17 compiler)
   We completed 384 of the 1046 cases and then stopped, so nothing is claimed about how many such colourings exist. The proper one
   turned up in case 0, which is long and was not finished. The result does not depend on this program: verify.py and the Lean file check the colouring itself.

   Facts used. (1) 64 vertices, 19 classes, every class has >= 3 vertices (18 other classes, 6 neighbours a vertex), so >= 12 classes have
   exactly 3. (2) A class T of size 3 ("triple") has 18 edges to 18 classes: its vertices are pairwise at distance >= 3 and its 18
   neighbours lie in 18 different classes, so every other class meets N(T) exactly once. (3) Hence two triple classes S, T are disjoint
   with |S n N(T)| = 1.
   Case split: T1 = fixed representative of the least type occurring (336 < 444 < 345 < 334, by pairwise distances; each type is one
   orbit of the cube group); T2 = representative of the least orbit (under the stabiliser of T1) of triples occurring besides T1; earlier
   orbits are deleted. Then branch on an undecided vertex v: v lies in one of the remaining triples, or in a class of size >= 4 ("big",
   set B; |B| <= 28). Leaf: all vertices decided; split B into 19-t classes of size >= 4, each meeting every N(Ti) once, and test
   completeness directly from the definition. */
#include <bits/stdc++.h>
#include <immintrin.h> // _pext_u64
using namespace std;typedef unsigned long long u64;typedef vector<int> VI;
#define PC __builtin_popcountll
#define CT __builtin_ctzll
u64 nb1[64];u64 nb(u64 s){u64 r=0;while(s){r|=nb1[CT(s)];s&=s-1;}return r;}
struct Tr{u64 s,n;int ty;};int dst(int a,int b){return PC((u64)(a^b));}
long nodes=0,leaves=0,sols=0,proper=0;FILE*out;
Tr ch[20];int nc;long lvl[24];
void solution(vector<u64>&cl){ // direct verification from the definition
 int col[64];memset(col,-1,sizeof col);for(int i=0;i<(int)cl.size();i++)for(u64 s=cl[i];s;s&=s-1)col[CT(s)]=i;set<pair<int,int>>P;int in=0;for(int x=0;x<64;x++)for(int b=0;b<6;b++){int y=x^(1<<b);if(x<y){if(col[x]==col[y])in++;else P.insert({min(col[x],col[y]),max(col[x],col[y])});}}
 if(cl.size()!=19||P.size()!=171)return;sols++;if(!in)proper++;fprintf(out,"SOL inner %d t %d :",in,nc);for(int x=0;x<64;x++)fprintf(out," %d",col[x]);fprintf(out,"\n");fflush(out);}
u64 conf[64];
void leafrec(u64 rest,int b,u64*cl,u64*bad){ // assign vertices of rest to b named classes
 if(!rest){vector<u64>v;for(int i=0;i<nc;i++)v.push_back(ch[i].s);for(int i=0;i<b;i++){if(PC(cl[i])<4)return;v.push_back(cl[i]);}solution(v);return;}
 int bx=-1,bn=99;for(u64 s=rest;s;s&=s-1){int x=CT(s),k=0;for(int i=0;i<b;i++)k+=!(bad[i]>>x&1);if(k<bn){bn=k;bx=x;if(k<2)break;}}if(!bn)return;
 for(int i=0;i<b;i++)if(!(bad[i]>>bx&1)){u64 o=cl[i],p=bad[i];cl[i]|=1ull<<bx;bad[i]|=conf[bx];leafrec(rest&~(1ull<<bx),b,cl,bad);cl[i]=o;bad[i]=p;}}
void leaf(u64 B){leaves++;int b=19-nc;if(b>7||b<0)return;if(PC(B)!=7+3*b)return;for(u64 s=B;s;s&=s-1)conf[CT(s)]=0;for(int i=0;i<nc;i++){u64 q=ch[i].n&B;if(PC(q)!=b){fprintf(stderr,"BUG\n");exit(3);}for(u64 s=q;s;s&=s-1)conf[CT(s)]|=q;}
 u64 cl[8],bad[8];int k=0;u64 a=ch[0].n&B;for(u64 s=a;s;s&=s-1){int x=CT(s);cl[k]=1ull<<x;bad[k]=conf[x];k++;}leafrec(B&~a,b,cl,bad);}
struct Pool{vector<u64>buf;};
template<int W>struct Lv{alignas(64) u64 cp[W*64][W];alignas(64) u64 has[64][W];Tr t[W*64];};
static Lv<1> L1[24];static Lv<2> L2[24];static Lv<4> L4[24];static Lv<8> L8[24];static Lv<48> L48;
template<int W,int V>void shrink(const Lv<W>&A,const u64*cd,Lv<V>&N,u64*nd){int id[V*64],k=0;for(int w=0;w<W;w++)for(u64 s=cd[w];s;s&=s-1)id[k++]=w*64+CT(s);memset(N.has,0,sizeof N.has);memset(nd,0,8*V);
 for(int i=0;i<k;i++){N.t[i]=A.t[id[i]];nd[i>>6]|=1ull<<(i&63);for(u64 s=N.t[i].s;s;s&=s-1)N.has[CT(s)][i>>6]|=1ull<<(i&63);
  const u64*r=A.cp[id[i]];u64 acc=0;int fill=0,o=0;for(int w=0;w<W;w++)if(cd[w]){u64 x=_pext_u64(r[w],cd[w]);int m=PC(cd[w]);acc|=x<<fill;if(fill+m>=64){N.cp[i][o++]=acc;acc=fill?x>>(64-fill):0;fill=fill+m-64;}else fill+=m;}
  if(o<V){N.cp[i][o++]=acc;while(o<V)N.cp[i][o++]=0;}}}
template<int W>void rec(const Lv<W>&A,u64*cd,u64 und,u64 B,int d);
template<int W>void go(const Lv<W>&A,u64*cd,int cnt,u64 und,u64 B,int d){
 if constexpr(W>8){if(cnt<=512){alignas(64) u64 nd[8];shrink<W,8>(A,cd,L8[d],nd);rec<8>(L8[d],nd,und,B,d);return;}}
 else if constexpr(W>4){if(cnt<=256){alignas(64) u64 nd[4];shrink<W,4>(A,cd,L4[d],nd);rec<4>(L4[d],nd,und,B,d);return;}}
 else if constexpr(W>2){if(cnt<=128){alignas(64) u64 nd[2];shrink<W,2>(A,cd,L2[d],nd);rec<2>(L2[d],nd,und,B,d);return;}}
 else if constexpr(W>1){if(cnt<=64){alignas(64) u64 nd[1];shrink<W,1>(A,cd,L1[d],nd);rec<1>(L1[d],nd,und,B,d);return;}}
 rec<W>(A,cd,und,B,d);}
template<int W>inline void counts(const Lv<W>&A,const u64*cd,unsigned char*c8,int*ci){
 for(int v=0;v<64;v++){int r=0;for(int w=0;w<W;w++)r+=PC(cd[w]&A.has[v][w]);ci[v]=r;}}
template<int W>void rec(const Lv<W>&A,u64*cd,u64 und,u64 B,int d){
 // loop over the chain "bx is big"
 alignas(64) int ci[64];alignas(64) u64 c[W];memcpy(c,cd,8*W);
 while(1){nodes++;lvl[nc]++;counts<W>(A,c,nullptr,ci);int bx=-1,bc=1<<30;u64 z=0;for(u64 s=und;s;s&=s-1){int v=CT(s);if(!ci[v])z|=1ull<<v;else if(ci[v]<bc)bc=ci[v],bx=v;}
  B|=z;und&=~z;if(PC(B)>28)return;
  if(z)for(int i=0;i<nc;i++)if(PC(ch[i].n&B)>7)return;
  if(!und){leaf(B);return;}
  for(int w=0;w<W;w++)for(u64 s=c[w]&A.has[bx][w];s;s&=s-1){int q=w*64+CT(s);const Tr&t=A.t[q];if(PC(t.n&B)>7)continue;alignas(64) u64 nd[W];int cnt=0;for(int k=0;k<W;k++){nd[k]=c[k]&A.cp[q][k];cnt+=PC(nd[k]);}
    ch[nc++]=t;go<W>(A,nd,cnt,und&~t.s,B,d+1);nc--;}
  // bx big
  B|=1ull<<bx;und&=~(1ull<<bx);if(PC(B)>28)return;for(int i=0;i<nc;i++)if(PC(ch[i].n&B)>7)return;
  for(int w=0;w<W;w++)c[w]&=~A.has[bx][w];if(!und){leaf(B);return;}}}
int main(int argc,char**v){if(argc<2||(string(v[1])!="list"&&argc<4)){puts("usage: tight6 list | tight6 run CASE_FROM CASE_TO");return 1;}for(int x=0;x<64;x++)for(int b=0;b<6;b++)nb1[x]|=1ull<<(x^(1<<b));out=stdout;
 vector<array<int,3>>ord={{3,3,6},{4,4,4},{3,4,5},{3,3,4}};vector<Tr>T;map<u64,int>id;
 for(int a=0;a<64;a++)for(int b=a+1;b<64;b++)if(dst(a,b)>=3)for(int d=b+1;d<64;d++)if(dst(a,d)>=3&&dst(b,d)>=3){u64 s=1ull<<a|1ull<<b|1ull<<d;array<int,3>q={dst(a,b),dst(a,d),dst(b,d)};sort(q.begin(),q.end());int t=find(ord.begin(),ord.end(),q)-ord.begin();if(t>3){puts("unknown type");return 1;}id[s]=T.size();T.push_back({s,nb(s),t});}
 // cube group as vertex maps
 vector<array<unsigned char,64>>Gp;{int p[6]={0,1,2,3,4,5};do for(int f=0;f<64;f++){array<unsigned char,64>g;for(int x=0;x<64;x++){int y=0;for(int i=0;i<6;i++)if(x>>i&1)y|=1<<p[i];g[x]=y^f;}Gp.push_back(g);}while(next_permutation(p,p+6));}
 struct Case{int t1,t2,orb,osz;};vector<Case>cs;vector<vector<int>>orbOf(4);vector<int>r1(4);
 for(int ty=0;ty<4;ty++){int r=-1,ct=0;for(int i=0;i<(int)T.size();i++)if(T[i].ty==ty){if(r<0)r=i;ct++;}r1[ty]=r;auto im=[&](const array<unsigned char,64>&g,u64 s){u64 q=0;for(;s;s&=s-1)q|=1ull<<g[CT(s)];return q;};
  vector<int>St;set<u64>O;for(int k=0;k<(int)Gp.size();k++){u64 q=im(Gp[k],T[r].s);O.insert(q);if(q==T[r].s)St.push_back(k);}if((int)O.size()!=ct){puts("type is not one orbit");return 1;}
  auto&oo=orbOf[ty];oo.assign(T.size(),-1);vector<pair<int,int>>reps;for(int i=0;i<(int)T.size();i++)if(T[i].ty>=ty&&!(T[i].s&T[r].s)&&PC(T[i].s&T[r].n)==1&&oo[i]<0){int sz=0;for(int k:St){int j=id[im(Gp[k],T[i].s)];if(oo[j]<0)oo[j]=i,sz++;}reps.push_back({-sz,i});}
  sort(reps.begin(),reps.end());map<int,int>rk;for(int i=0;i<(int)reps.size();i++){rk[reps[i].second]=i;cs.push_back({r,reps[i].second,i,-reps[i].first});}for(auto&x:oo)if(x>=0)x=rk[x];if(string(v[1])=="list")printf("type %d: %d triples, stabiliser %zu, orbits of T2 %zu\n",ty,ct,St.size(),reps.size());}
 if(string(v[1])=="list"){printf("cases %zu\n",cs.size());return 0;}
 int A=atoi(v[2]),Bc=atoi(v[3]);for(int q=A;q<Bc&&q<(int)cs.size();q++){auto&K=cs[q];int ty=T[K.t1].ty;auto&oo=orbOf[ty];Tr T1=T[K.t1],T2=T[K.t2];long n0=nodes,l0=leaves;double t0=clock();
  int n=0;for(int i=0;i<(int)T.size();i++)if(oo[i]>=K.orb&&i!=K.t2&&!(T[i].s&T2.s)&&PC(T[i].s&T2.n)==1){if(n>=48*64){puts("overflow");return 2;}L48.t[n++]=T[i];}
  memset(L48.has,0,sizeof L48.has);memset(L48.cp,0,sizeof L48.cp);alignas(64) static u64 cd[48];memset(cd,0,sizeof cd);
  for(int i=0;i<n;i++){cd[i>>6]|=1ull<<(i&63);for(u64 s=L48.t[i].s;s;s&=s-1)L48.has[CT(s)][i>>6]|=1ull<<(i&63);for(int j=0;j<n;j++)if(!(L48.t[i].s&L48.t[j].s)&&PC(L48.t[i].s&L48.t[j].n)==1)L48.cp[i][j>>6]|=1ull<<(j&63);}
  nc=0;ch[nc++]=T1;ch[nc++]=T2;go<48>(L48,cd,n,~(T1.s|T2.s),0,0);
  printf("CASE %d type %d orb %d size %d cand %d nodes %ld leaves %ld sols %ld proper %ld sec %.1f\n",q,ty,K.orb,K.osz,n,nodes-n0,leaves-l0,sols,proper,(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout);}
}
