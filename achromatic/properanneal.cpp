/* Simulated annealing for proper complete colourings of the n-cube with a group of symmetries: colour the 2^n vertices
   with M colours, invariant under a group G of symmetries of the cube. The cost is the number of orbits of colour pairs
   that no edge joins plus the number of orbits of edges that lie inside a colour class; cost 0 is a proper complete
   colouring. G is drawn at random (signed permutations of the coordinates, order between MIN_ORDER and MAX_ORDER) and
   acts on the colours by a random union of coset actions; a type is dropped when it has fewer orbits of edges than
   orbits of colour pairs. Every type gets one short run, the best ones get longer runs. n = 6 to 9.
   This is ../a9/groupanneal.cpp with the edges inside classes added to the cost.
   Usage: ./properanneal n M SEED SECONDS MIN_ORDER MAX_ORDER MOVES_PER_RUN T_START T_END [SOLUTIONS]
   Examples: ./properanneal 8 42 1 600 10 10 3000000 0.5 0.15   finds 42 colours for n = 8 in seconds,
             ./properanneal 7 28 1 600 3 12 1000000 0.5 0.15    finds 28 colours for n = 7 in seconds.
   SECONDS is only a time limit, and the same command gives the same result.
   The colourings in partition7.txt and partition8.txt came from an earlier version that shared its effort by the
   clock, so those runs cannot be repeated exactly.
   Build: c++ -O3 -std=c++17 -o properanneal properanneal.cpp
   The results do not depend on this program: verify.py and the Lean file check the colourings themselves. */
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64; typedef vector<int> VI;
static u64 s0=1,s1=2; static inline u64 rn(){u64 a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
static inline double ru(){return (rn()>>11)*(1.0/9007199254740992.0);} static inline unsigned rb(unsigned k){return ((rn()>>32)*k)>>32;}
int n,M,N; double now(){timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
struct El{array<signed char,10>p;int t; bool operator<(const El&o)const{return t!=o.t?t<o.t:p<o.p;} bool operator==(const El&o)const{return t==o.t&&p==o.p;}};
int app(const El&e,int x){int y=0;for(int i=0;i<n;i++)if(x>>i&1)y|=1<<e.p[i];return y^e.t;}
El mul(const El&a,const El&b){El c;c.p.fill(0);for(int i=0;i<n;i++)c.p[i]=a.p[b.p[i]];c.t=app(a,b.t);return c;}
El idn(){El e;e.p.fill(0);for(int i=0;i<n;i++)e.p[i]=i;e.t=0;return e;}
typedef bitset<256> BS;
struct Grp{vector<El>e;vector<VI>m;VI inv;vector<vector<short>>v;vector<BS>subs;VI rep,osz,oo,oe;vector<BS>stab;int EO;string desc;};
bool closure(vector<El>g,int cap,vector<El>&out){set<El>S;out.clear();out.push_back(idn());S.insert(out[0]);for(size_t i=0;i<out.size();i++)for(auto&x:g){El y=mul(x,out[i]);if(S.insert(y).second){out.push_back(y);if((int)out.size()>cap)return false;}}return true;}
// permutation overgroups on n points
vector<vector<array<signed char,10>>> over; vector<string> oname;
array<signed char,10> rperm(int k){auto&g=over[k];array<signed char,10>r;for(int i=0;i<10;i++)r[i]=i;for(int s=0;s<24;s++)if(rn()&1){auto&h=g[rb(g.size())];array<signed char,10>q=r;for(int i=0;i<n;i++)q[i]=h[r[i]];r=q;}return r;}
void addo(string nm,vector<VI>gs){vector<array<signed char,10>>v;for(auto&g:gs){array<signed char,10>a;for(int i=0;i<10;i++)a[i]=i<(int)g.size()?g[i]:i;v.push_back(a);}over.push_back(v);oname.push_back(nm);}
VI cyc(vector<VI>c){VI p(10);iota(p.begin(),p.end(),0);for(auto&z:c)for(size_t i=0;i<z.size();i++)p[z[i]]=z[(i+1)%z.size()];return p;}
void overgroups(){
 if(n==9){addo("Syl2",{cyc({{0,1}}),cyc({{0,2},{1,3}}),cyc({{4,5}}),cyc({{4,6},{5,7}}),cyc({{0,4},{1,5},{2,6},{3,7}})});
  addo("AGL23",{cyc({{0,1,2},{3,4,5},{6,7,8}}),cyc({{0,3,6},{1,4,7},{2,5,8}}),cyc({{1,2},{4,5},{7,8}}),cyc({{1,3},{2,6},{5,7}}),cyc({{3,4,5},{6,8,7}})});
  addo("S3wrS3",{cyc({{0,1,2}}),cyc({{0,1}}),cyc({{0,3,6},{1,4,7},{2,5,8}}),cyc({{0,3},{1,4},{2,5}})});
  addo("AGL17xS2",{cyc({{0,1,2,3,4,5,6}}),cyc({{1,3,2,6,4,5}}),cyc({{7,8}})});
  { // AGammaL(1,8) on 0..7, x->ax, x->x+b, x->x^2, field x^3=x+1
   auto mu=[](int a,int b){int r=0;for(int i=0;i<3;i++)if(b>>i&1)r^=a<<i;for(int i=4;i>=3;i--)if(r>>i&1)r^=11<<(i-3);return r;};VI a(9),b(9),c(9);for(int i=0;i<8;i++){a[i]=mu(i,2);b[i]=i^1;c[i]=mu(i,i);}a[8]=b[8]=c[8]=8;addo("AGaL18",{a,b,c});
   VI inv(9);for(int i=1;i<8;i++)for(int j=1;j<8;j++)if(mu(i,j)==1)inv[i]=j;inv[0]=8;inv[8]=0;addo("PGaL28",{a,b,c,inv});}
  addo("S3xS6",{cyc({{0,1,2}}),cyc({{0,1}}),cyc({{3,4,5,6,7,8}}),cyc({{3,4}})});
  addo("D9",{cyc({{0,1,2,3,4,5,6,7,8}}),cyc({{1,8},{2,7},{3,6},{4,5}}),cyc({{1,2,4,8,7,5},{3,6}})});
  addo("S5xS4",{cyc({{0,1,2,3,4}}),cyc({{0,1}}),cyc({{5,6,7,8}}),cyc({{5,6}})});
  addo("GL32x",{cyc({{0,1,2,3,4,5,6}}),cyc({{1,2},{3,6}}),cyc({{7,8}})});
 } {VI a(n),b(n);for(int i=0;i<n;i++)a[i]=(i+1)%n,b[i]=i;swap(b[0],b[1]);addo("Sn",{a,b});if(n==6){addo("S3wrS2",{cyc({{0,1,2}}),cyc({{0,1}}),cyc({{0,3},{1,4},{2,5}})});addo("PGL25",{cyc({{0,1,2,3,4}}),cyc({{1,2,4,3}}),cyc({{0,5},{2,3}})});addo("S2wrS3",{cyc({{0,1}}),cyc({{0,2,4},{1,3,5}}),cyc({{0,2},{1,3}})});}if(n==7){addo("GL32",{cyc({{0,1,2,3,4,5,6}}),cyc({{1,2},{3,6}})});addo("AGL17",{cyc({{0,1,2,3,4,5,6}}),cyc({{1,3,2,6,4,5}})});addo("S3xS4",{cyc({{0,1,2}}),cyc({{0,1}}),cyc({{3,4,5,6}}),cyc({{3,4}})});}if(n==8){addo("AGL18",{cyc({{0,1,2,3,4,5,6}}),cyc({{0,7},{1,3},{2,6},{4,5}}),cyc({{1,2},{3,6}})});addo("S4wrS2",{cyc({{0,1,2,3}}),cyc({{0,1}}),cyc({{0,4},{1,5},{2,6},{3,7}})});addo("S6xS2",{cyc({{0,1,2,3,4,5}}),cyc({{0,1}}),cyc({{6,7}})});}if(n==8)addo("Syl2",{cyc({{0,1}}),cyc({{0,2},{1,3}}),cyc({{4,5}}),cyc({{4,6},{5,7}}),cyc({{0,4},{1,5},{2,6},{3,7}})});}}
bool mkgroup(int mn,int mx,Grp&G){int k=rb(over.size());int ng=1+rb(3);vector<El>g;for(int i=0;i<ng;i++){El e;e.p=rperm(k);for(int j=n;j<10;j++)e.p[j]=0;e.t=rb(N);
   if(rb(2)){ // take a random power to lower the order
     int q=1+rb(4);El f=e;for(int i=1;i<q;i++)f=mul(e,f);e=f;}g.push_back(e);}
 if(!closure(g,mx,G.e)||(int)G.e.size()<mn)return false; int m=G.e.size();G.desc=oname[k];
 map<El,int>id;for(int i=0;i<m;i++)id[G.e[i]]=i;G.m.assign(m,VI(m));G.inv.assign(m,0);for(int i=0;i<m;i++)for(int j=0;j<m;j++){G.m[i][j]=id[mul(G.e[i],G.e[j])];if(!G.m[i][j])G.inv[i]=j;}
 G.v.assign(m,vector<short>(N));for(int i=0;i<m;i++)for(int x=0;x<N;x++)G.v[i][x]=app(G.e[i],x);
 G.rep.clear();G.osz.clear();G.stab.clear();G.oo.assign(N,-1);G.oe.assign(N,0);for(int x=0;x<N;x++)if(G.oo[x]<0){int o=G.rep.size(),c=0;BS s;for(int i=0;i<m;i++){int y=G.v[i][x];if(y==x)s[i]=1;if(G.oo[y]<0){G.oo[y]=o;G.oe[y]=i;c++;}}G.rep.push_back(x);G.osz.push_back(c);G.stab.push_back(s);}
 vector<char>seen(N*n);G.EO=0;for(int x=0;x<N;x++)for(int b=0;b<n;b++)if(!(x>>b&1)&&!seen[x*n+b]){G.EO++;for(int i=0;i<m;i++){int u=G.v[i][x],w=G.v[i][x^(1<<b)];int bb=__builtin_ctz(u^w);seen[min(u,w)*n+bb]=1;}}
 return true;}
BS gensub(const Grp&G,VI g){BS s;VI q={0};s[0]=1;for(size_t i=0;i<q.size();i++)for(int x:g){int y=G.m[x][q[i]];if(!s[y]){s[y]=1;q.push_back(y);}}return s;}
BS canon(const Grp&G,const BS&s){int m=G.e.size();BS b=s;string bs=s.to_string();for(int g=0;g<m;g++){BS t;for(int i=0;i<m;i++)if(s[i])t[G.m[G.m[g][i]][G.inv[g]]]=1;string x=t.to_string();if(x<bs)bs=x,b=t;}return b;}
struct Ty{shared_ptr<Grp>G;vector<BS>H;int PO;int best=1e9;double sum=0;int runs=0;string nm;};
struct Inst{int O,P;vector<VI>act,al;vector<vector<char>>ok;vector<VI>pid;struct E{int o,i,j;};vector<vector<E>>ad;vector<char>diag;};
void actions(const Ty&t,vector<VI>&act){auto&G=*t.G;int m=G.e.size();act.assign(m,VI(M));int k=0;for(auto&H:t.H){VI co(m,-1);VI rp;for(int g=0;g<m;g++)if(co[g]<0){for(int h=0;h<m;h++)if(H[h])co[G.m[g][h]]=rp.size();rp.push_back(g);}for(int g=0;g<m;g++)for(size_t c=0;c<rp.size();c++)act[g][k+c]=k+co[G.m[g][rp[c]]];k+=rp.size();}}
int pairorb(const Ty&t,const vector<VI>&act){int m=act.size();long f=0;for(int g=0;g<m;g++){int a=0,b=0;for(int c=0;c<M;c++){int d=act[g][c];if(d==c)a++;else if(act[g][d]==c)b++;}f+=a*(a-1)/2+b/2;}return f/m;}
bool build(const Ty&t,Inst&I){auto&G=*t.G;int m=G.e.size();actions(t,I.act);I.O=G.rep.size();I.al.assign(I.O,{});I.ok.assign(I.O,vector<char>(M,0));
 for(int o=0;o<I.O;o++){for(int c=0;c<M;c++){bool k=true;for(int g=0;g<m&&k;g++)if(G.stab[o][g]&&I.act[g][c]!=c)k=false;if(k)I.al[o].push_back(c),I.ok[o][c]=1;}if(I.al[o].empty())return false;}
 I.pid.assign(M,VI(M,-1));I.P=0;I.diag.clear();for(int c=0;c<M;c++)for(int d=c;d<M;d++)if(I.pid[c][d]<0){for(int g=0;g<m;g++){int x=I.act[g][c],y=I.act[g][d];I.pid[x][y]=I.pid[y][x]=I.P;}I.diag.push_back(c==d);I.P++;}
 I.ad.assign(I.O,{});vector<char>seen(N*n);for(int x=0;x<N;x++)for(int b=0;b<n;b++){int y=x^(1<<b);if(y<x||seen[x*n+b])continue;for(int i=0;i<m;i++){int u=G.v[i][x],w=G.v[i][y];seen[min(u,w)*n+__builtin_ctz(u^w)]=1;}int o=G.oo[x],q=G.oo[y];I.ad[o].push_back({q,G.oe[x],G.oe[y]});if(q!=o)I.ad[q].push_back({o,G.oe[y],G.oe[x]});}
 return true;}
int cur[1024],cnt[8192],bestc[1024]; // diagonal pair orbits count the edges inside classes, offset by 2^28
int anneal(Inst&I,const Grp&G,long IT,double T0,double T1){int O=I.O,m=I.act.size();for(int o=0;o<O;o++)cur[o]=I.al[o][rb(I.al[o].size())];
 memset(cnt,0,sizeof cnt);for(int p=0;p<I.P;p++)if(I.diag[p])cnt[p]=1<<28;
 for(int o=0;o<O;o++)for(auto&e:I.ad[o])if(e.o>=o)cnt[I.pid[I.act[e.i][cur[o]]][I.act[e.j][cur[e.o]]]]++;
 int miss=0;for(int p=0;p<I.P;p++)miss+=I.diag[p]?cnt[p]-(1<<28):!cnt[p];int best=miss;memcpy(bestc,cur,sizeof cur);double T=T0;double f=pow(T1/T0,1024.0/IT);
 auto rem=[&](int o){int d=0,c=cur[o];for(auto&e:I.ad[o]){int p=I.pid[I.act[e.i][c]][I.act[e.j][cur[e.o]]];--cnt[p];if(I.diag[p])d--;else d+=!cnt[p];}return d;};
 auto add=[&](int o){int d=0,c=cur[o];for(auto&e:I.ad[o]){int p=I.pid[I.act[e.i][c]][I.act[e.j][cur[e.o]]];if(I.diag[p])d--;else d+=!cnt[p];cnt[p]++;}return -d;};
 for(long it=0;it<IT;it++){if(!(it&1023))T*=f;int o=rb(O),c=cur[o],nc,q=-1,qc=0;
  if(rn()&1){q=rb(O);if(q==o)continue;nc=I.act[rb(m)][cur[q]];qc=cur[q];if(!I.ok[o][nc]||!I.ok[q][c])continue;}else nc=I.al[o][rb(I.al[o].size())];
  if(nc==c)continue;int d=rem(o);cur[o]=nc;d+=add(o);if(q>=0){d+=rem(q);cur[q]=c;d+=add(q);}
  if(d<=0||ru()<exp(-d/T)){miss+=d;if(miss<best){best=miss;memcpy(bestc,cur,sizeof cur);if(!miss)break;}}
  else{if(q>=0){rem(q);cur[q]=qc;add(q);}rem(o);cur[o]=c;add(o);}}
 return best;}
int main(int c,char**v){n=atoi(v[1]);M=atoi(v[2]);N=1<<n;s0=atoi(v[3])*7919+1;s1=88172645463325252ULL;for(int i=0;i<20;i++)rn();double secs=atof(v[4]);int mn=atoi(v[5]),mx=atoi(v[6]);long IT=atol(v[7]);double T0=atof(v[8]),T1=atof(v[9]);int stopf=c>10?atoi(v[10]):1;
 overgroups();int smin=(M-1+n-1)/n;map<int,vector<Ty>>pool;double st=now();long ng=0,nt=0,runs=0;int found=0;
 auto report=[&](Ty&t,Inst&I){auto&G=*t.G;printf("FOUND n=%d M=%d %s :",n,M,t.nm.c_str());for(int x=0;x<N;x++)printf(" %d",I.act[G.oe[x]][bestc[G.oo[x]]]);puts("");fflush(stdout);found++;};
 double texp=0,tdeep=0;
 while(now()-st<secs&&found<stopf){
  if(texp<=tdeep||pool.empty()){auto G=make_shared<Grp>();int tr=0;while(!mkgroup(mn,mx,*G)&&tr<100000)tr++;ng++;int m=G->e.size();
   // quick bound: pair orbits >= pairs/m
   if((long)G->EO*m<(long)M*(M-1)/2){texp+=2e5;continue;}
   set<string>cs;G->subs.clear();auto ad=[&](BS s){if(m/(int)s.count()>M)return;BS k=canon(*G,s);if(cs.insert(k.to_string()).second)G->subs.push_back(k);};
   {BS e;e[0]=1;ad(e);}for(auto&s:G->stab)ad(s);for(int i=0;i<30;i++){VI g;int q=1+rb(2);for(int j=0;j<q;j++)g.push_back(rb(m));BS s=gensub(*G,g);if(s.count()<=48)ad(s);}
   if(G->subs.empty()){texp+=2e5;continue;}
   set<string>tried;
   for(int a=0;a<20;a++){Ty t;t.G=G;int left=M;VI pick;double pw=ru()*2.5;while(left){vector<double>w;double W=0;for(auto&s:G->subs){int d=m/s.count();double x=d<=left?pow(d,pw):0;w.push_back(x);W+=x;}if(W==0)break;double r=ru()*W;int i=0;while(i<(int)w.size()-1&&(r-=w[i])>0)i++;if(w[i]==0)continue;pick.push_back(i);left-=m/G->subs[i].count();}
    if(left)continue;sort(pick.begin(),pick.end());string key;map<string,int>h;for(int i:pick){t.H.push_back(G->subs[i]);key+=to_string(i)+",";h[to_string(m/G->subs[i].count())]++;}if(!tried.insert(key).second)continue;
    vector<VI>act;actions(t,act);t.PO=pairorb(t,act);if(t.PO>G->EO)continue;
    Inst I;if(!build(t,I))continue;
    // each class orbit needs smin*d vertices from orbits allowed there
    {bool ok=true;int k=0;for(auto&H:t.H){int d=m/H.count();long have=0;for(int o=0;o<I.O;o++){bool z=false;for(int j=0;j<d;j++)z|=I.ok[o][k+j];if(z)have+=G->osz[o];}if(have<(long)smin*d)ok=false;k+=d;}if(!ok)continue;}
    t.nm="ord="+to_string(m)+" G="+G->desc+" cls=";for(auto&q:h)t.nm+=q.first+"^"+to_string(q.second)+",";t.nm+=" EO="+to_string(G->EO)+" PO="+to_string(t.PO)+" O="+to_string(I.O);
    nt++;int b=anneal(I,*G,IT/10,T0,T1);runs++;texp+=IT/10;t.best=b;t.runs=1;if(!b){report(t,I);if(found>=stopf)break;}
    auto&P=pool[m];P.push_back(t);if(P.size()>60){sort(P.begin(),P.end(),[](const Ty&a,const Ty&b){return a.best+.03*a.runs<b.best+.03*b.runs;});P.resize(30);}
   }texp+=2e5;}
  else{vector<int>ks;for(auto&p:pool)ks.push_back(p.first);auto&P=pool[ks[rb(ks.size())]];int k=0;double bs=1e18;for(size_t i=0;i<P.size();i++){double s=P[i].best+.03*P[i].runs+ru()*.3;if(s<bs)bs=s,k=i;}
   Inst I;build(P[k],I);int b=anneal(I,*P[k].G,IT,T0,T1);runs++;P[k].runs++;P[k].best=min(P[k].best,b);if(!b)report(P[k],I);tdeep+=IT;}
 }
 printf("seed %s groups %ld types %ld runs %ld\n",v[3],ng,nt,runs);for(auto&p:pool){auto&P=p.second;sort(P.begin(),P.end(),[](const Ty&a,const Ty&b){return a.best<b.best;});for(size_t i=0;i<P.size()&&i<3;i++)printf("best %d runs %d %s\n",P[i].best,P[i].runs,P[i].nm.c_str());}}
