/* Simulated annealing for A275646 with symmetry: colour the 2^n vertices of the n-cube with M colours, invariant
   under a cyclic group of symmetries <g>, and minimise the number of orbits of colour pairs that no edge joins.
   g is a signed permutation of the coordinates and permutes the colours by pi; the program tries the types (g, pi).
   Usage: ./symanneal n M SEED SECONDS MIN_ORDER MAX_ORDER MOVES_PER_RUN T_START T_END [SOLUTIONS] [TYPE_OF_g] [TYPE_OF_pi]
   The partition in partition.txt came from: ./symanneal 8 42 51 300 6 6 10000000 0.35 0.15 1 6+1+1- "2^3,6^6,"
   ("6+1+1-" rotates 6 coordinates, fixes one and complements one; "2^3,6^6," means that g permutes the 42 sets in
   3 cycles of length 2 and 6 cycles of length 6.) It stops at the first solution, here
   the 31st run, after about a minute; 300 is the time limit in seconds.
   Build: c++ -O3 -o symanneal symanneal.cpp
   The result does not depend on this program: verify.py and the Lean file check the partition itself. */
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64;
static u64 s0=1,s1=2; static inline u64 rn(){u64 a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
static inline double ru(){return (rn()>>11)*(1.0/9007199254740992.0);} static inline unsigned rb(unsigned k){return ((rn()>>32)*k)>>32;}
int n,M,N; double now(){timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
struct G{string name;vector<int>g;int ord;vector<int>rep,osz,oi,oo;map<int,int>h;};
vector<G> gs;
void gen(int left,int mx,vector<pair<int,int>>&c){ if(!left){ // cycles (len, sign)
  vector<int>p(n);int t=0,k=0;string nm;for(auto&q:c){for(int i=0;i<q.first;i++)p[k+i]=k+(i+1)%q.first;if(q.second)t|=1<<k;k+=q.first;nm+=to_string(q.first)+(q.second?"-":"+");}
  G a;a.name=nm;a.g.resize(N);for(int x=0;x<N;x++){int y=0;for(int i=0;i<n;i++)if(x>>i&1)y|=1<<p[i];a.g[x]=y^t;}
  a.oi.assign(N,-1);a.oo.assign(N,-1);a.ord=1;for(int x=0;x<N;x++)if(a.oo[x]<0){int y=x,i=0;while(a.oo[y]<0){a.oo[y]=a.rep.size();a.oi[y]=i++;y=a.g[y];}a.rep.push_back(x);a.osz.push_back(i);a.h[i]++;a.ord=a.ord/__gcd(a.ord,i)*i;}
  gs.push_back(a);return;}
 for(int l=min(left,mx);l;l--)for(int s=0;s<2;s++){ if(!c.empty()&&c.back().first==l&&s<c.back().second)continue; c.push_back({l,s});gen(left-l,l,c);c.pop_back();}}
struct Ty{int g;vector<int>cyc;int best=1e9;double sum=0;int runs=0;};
struct Inst{int O,P;vector<vector<int>>pw,al;vector<vector<int>>pid;struct E{int o,i,j;};vector<vector<E>>ad;vector<int>osz;vector<int>diag;};
bool build(const Ty&t,Inst&I){const G&a=gs[t.g];int m=a.ord;vector<int>pi(M),cl(M);int k=0;for(int d:t.cyc){for(int i=0;i<d;i++){pi[k+i]=k+(i+1)%d;cl[k+i]=d;}k+=d;}
 I.pw.assign(m,vector<int>(M));for(int c=0;c<M;c++){int x=c;for(int i=0;i<m;i++){I.pw[i][c]=x;x=pi[x];}}
 I.O=a.rep.size();I.osz=a.osz;I.al.assign(I.O,{});for(int o=0;o<I.O;o++){for(int c=0;c<M;c++)if(a.osz[o]%cl[c]==0)I.al[o].push_back(c);if(I.al[o].empty())return false;}
 I.pid.assign(M,vector<int>(M,-1));I.P=0;I.diag.clear();for(int c=0;c<M;c++)for(int d=c;d<M;d++)if(I.pid[c][d]<0){int x=c,y=d;for(int i=0;i<m;i++){I.pid[x][y]=I.pid[y][x]=I.P;x=pi[x];y=pi[y];}I.diag.push_back(c==d);I.P++;}
 I.ad.assign(I.O,{});vector<char>seen(N*n);for(int x=0;x<N;x++)for(int b=0;b<n;b++){int y=x^(1<<b);if(seen[x*n+b])continue;int u=x,v=y;for(int i=0;i<m;i++){int bb=__builtin_ctz(u^v);seen[u*n+bb]=seen[v*n+bb]=1;u=a.g[u];v=a.g[v];}
   int o=a.oo[x],q=a.oo[y];I.ad[o].push_back({q,a.oi[x],a.oi[y]});if(q!=o)I.ad[q].push_back({o,a.oi[y],a.oi[x]});}
 return true;}
int cur[1024],cnt[4096];
int anneal(Inst&I,long IT,double T0,double T1,int&fin){int O=I.O;for(int o=0;o<O;o++)cur[o]=I.al[o][rb(I.al[o].size())];
 memset(cnt,0,sizeof cnt);for(int p=0;p<I.P;p++)if(I.diag[p])cnt[p]=1<<28;
 for(int o=0;o<O;o++)for(auto&e:I.ad[o])if(e.o>=o)cnt[I.pid[I.pw[e.i][cur[o]]][I.pw[e.j][cur[e.o]]]]++;
 int miss=0;for(int p=0;p<I.P;p++)miss+=!cnt[p];int best=miss;double T=T0;double f=pow(T1/T0,1024.0/IT);
 auto rem=[&](int o){int d=0,c=cur[o];for(auto&e:I.ad[o])d+=!--cnt[I.pid[I.pw[e.i][c]][I.pw[e.j][cur[e.o]]]];return d;};
 auto add=[&](int o){int d=0,c=cur[o];for(auto&e:I.ad[o])d+=!cnt[I.pid[I.pw[e.i][c]][I.pw[e.j][cur[e.o]]]]++;return -d;};
 for(long it=0;it<IT;it++){if(!(it&1023))T*=f;int o=rb(O),c=cur[o],nc,q=-1,qc=0;
  if(rn()&1){q=rb(O);if(q==o||I.osz[q]!=I.osz[o])continue;int s=I.osz[o]>1?rb(I.osz[o]):0;nc=I.pw[s][cur[q]];qc=cur[q];}else nc=I.al[o][rb(I.al[o].size())];
  if(nc==c)continue;int d=rem(o);cur[o]=nc;d+=add(o);if(q>=0){d+=rem(q);cur[q]=c;d+=add(q);}
  if(d<=0||ru()<exp(-d/T)){miss+=d;if(miss<best){best=miss;if(!miss)break;}}
  else{if(q>=0){rem(q);cur[q]=qc;add(q);}rem(o);cur[o]=c;add(o);}}
 fin=miss;return best;}
int main(int c,char**v){n=atoi(v[1]);M=atoi(v[2]);N=1<<n;s0=atoi(v[3])*7919+1;s1=88172645463325252ULL;for(int i=0;i<20;i++)rn();double secs=atof(v[4]);int mn=atoi(v[5]),mx=atoi(v[6]);long IT=atol(v[7]);double T0=atof(v[8]),T1=atof(v[9]);
 int stopf=c>10?atoi(v[10]):1; string only=c>11?v[11]:"",pit=c>12?v[12]:"";
 vector<pair<int,int>>cc;gen(n,n,cc);vector<Ty>ty;int smin=(M-1+n-1)/n;
 for(int gi=0;gi<(int)gs.size();gi++){auto&a=gs[gi];if(a.ord<mn||a.ord>mx)continue;if(only!=""&&only!=a.name)continue;vector<int>dv;for(int d=a.ord;d;d--)if(a.ord%d==0){bool ok=false;for(auto&h:a.h)if(h.first%d==0)ok=true;if(ok)dv.push_back(d);}
  vector<int>cy;function<void(int,int)>rec=[&](int left,int k){if(!left){Ty t;t.g=gi;t.cyc=cy;
     // feasibility: classes in cycles of length e only use orbits of size divisible by e; greedy LP check by Hall-type sums
     bool ok=true;for(int e:dv){long need=0,have=0;for(int x:cy)if(x%e==0)need+=(long)x*smin;for(auto&h:a.h)if(h.first%e==0)have+=(long)h.first*h.second;if(need>have)ok=false;}
     // small orbits need short cycles
     for(auto&h:a.h){bool z=false;for(int x:cy)if(h.first%x==0)z=true;if(!z)ok=false;}
     if(pit!=""){map<int,int>h;for(int x:cy)h[x]++;string z;for(auto&q:h)z+=to_string(q.first)+"^"+to_string(q.second)+",";if(z!=pit)ok=false;}
     if(ok)ty.push_back(t);return;}if(k==(int)dv.size())return;int e=dv[k];int m=left/e;for(int q=m;q>=0;q--){for(int i=0;i<q;i++)cy.push_back(e);rec(left-q*e,k+1);for(int i=0;i<q;i++)cy.pop_back();}};rec(M,0);}
 fprintf(stderr,"types %zu\n",ty.size());double st=now();size_t idx=0;int found=0;long runs=0;
 while(now()-st<secs){int k;if(idx<ty.size())k=idx++;else{ // choose by lowest best (ord-normalised), tie by fewer runs
   if(rb(4)==0)k=rb(ty.size());else{k=-1;double bs=1e18;for(int t=0;t<24;t++){int q=rb(ty.size());double s=ty[q].best+0.02*ty[q].runs+ru()*.5;if(s<bs){bs=s;k=q;}}}}
  Inst I;if(!build(ty[k],I)){ty[k].best=9999;ty[k].runs++;continue;}int fin;int b=anneal(I,IT,T0,T1,fin);runs++;ty[k].runs++;ty[k].sum+=b;ty[k].best=min(ty[k].best,b);
  if(!b){const G&a=gs[ty[k].g];printf("FOUND n=%d M=%d g=%s ord=%d pi=",n,M,a.name.c_str(),a.ord);map<int,int>h;for(int x:ty[k].cyc)h[x]++;for(auto&q:h)printf("%d^%d ",q.first,q.second);printf(":");for(int x=0;x<N;x++)printf(" %d",I.pw[a.oi[x]][cur[a.oo[x]]]);puts("");fflush(stdout);if(++found>=stopf)break;}}
 sort(ty.begin(),ty.end(),[](const Ty&a,const Ty&b){return a.best<b.best||(a.best==b.best&&a.sum/max(1,a.runs)<b.sum/max(1,b.runs));});
 printf("seed %s runs %ld\n",v[3],runs);for(int i=0;i<(int)ty.size()&&i<25;i++){map<int,int>h;for(int x:ty[i].cyc)h[x]++;printf("best %d mean %.2f runs %d g=%s ord=%d pi=",ty[i].best,ty[i].sum/max(1,ty[i].runs),ty[i].runs,gs[ty[i].g].name.c_str(),gs[ty[i].g].ord);for(auto&q:h)printf("%d^%d ",q.first,q.second);puts("");}}
