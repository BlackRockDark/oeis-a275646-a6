/* Configurations for k = 5: the five colour classes that g = (123)(456) carries to themselves in a proper complete 29-colouring of the
   7-cube. They hold the 8 vertices fixed by g and E of the 40 vertex orbits of size 3 (E = 6, 7 or 8, see proof.md, section 4). The sets of
   E orbits are taken up to the symmetries of the cube that normalise <g>; for each set all admissible labellings are listed: no edge inside
   a class, all 10 pairs of classes joined, size at least 4, at least 8 edge orbits from each class to the blocks.
   Usage: ./gen5 E PART NPARTS   writes records of 5 x 16 bytes (bit v = vertex v) for the orbit sets with number = PART mod NPARTS
          ./gen5 E count         only counts
   Build: c++ -O3 -std=c++17 -o gen5 gen5.cpp */
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;typedef unsigned __int128 B;typedef vector<int> VI;
int g(int v){int r=v&64;for(int c=0;c<2;c++){int t=v>>(3*c)&7;r|=(((t<<1)|(t>>2))&7)<<(3*c);}return r;}
int E,mult[48][48];VI rep,fx;vector<array<array<u64,256>,5>>tab;long nsets=0,ncanon=0,ncfg=0;bool cnt;B VO[48];
int lab[16],node[16],nn;
int sfx[17];unsigned na[16]; // na = earlier nodes joined to node i; sfx[i] = pairs of nodes (a<b, b>=i) joined by an edge
void label(int i,int mx,unsigned jm,int miss,unsigned*cm){ // jm = pairs of labels already joined, miss = pairs of labels still to join, cm = nodes of each label
 if(miss>sfx[i])return; // each still unused pair of nodes joins at most one new pair of labels
if(i==nn){if(mx!=5)return;int f[5]={0},o[5]={0},ff[5]={0};bool jn[5][5]={{0}};for(int a=0;a<nn;a++){(node[a]<8?f:o)[lab[a]]++;for(int b=a+1;b<nn;b++){int w=mult[node[a]][node[b]];if(w){jn[lab[a]][lab[b]]=jn[lab[b]][lab[a]]=1;if(node[b]>=8||node[a]>=8)ff[lab[a]]+=w,ff[lab[b]]+=w;}}}
  for(int a=0;a<5;a++){if(f[a]+3*o[a]<4||2*f[a]+7*o[a]-ff[a]<8)return;for(int b=0;b<a;b++)if(!jn[a][b])return;}
  ncfg++;if(!cnt){B F[5]={0};for(int a=0;a<nn;a++)F[lab[a]]|=VO[node[a]];if(fwrite(F,16,5,stdout)!=5)exit(5);}return;}
 if(5-mx>nn-i)return;for(int c=0;c<=mx&&c<5;c++){if(cm[c]&na[i])continue;unsigned j2=jm;for(int d=0;d<5;d++)if(cm[d]&na[i])j2|=1u<<(5*max(c,d)+min(c,d));lab[i]=c;cm[c]|=1u<<i;label(i+1,max(mx,c+1),j2,10-__builtin_popcount(j2),cm);cm[c]&=~(1u<<i);}}
int FFmin,FFmax,PT=0,NP=1;
void sub(int from,int left,u64 S,int ff){if(ff>FFmax)return;if(!left){if(ff<FFmin)return;nsets++;for(auto&t:tab){u64 r=0;for(int b=0;b<5;b++)r|=t[b][S>>(8*b)&255];if(r<S)return;}ncanon++;nn=8;for(int i=0;i<8;i++)node[i]=i;for(u64 s=S;s;s&=s-1)node[nn++]=8+__builtin_ctzll(s);if(ncanon%NP==PT){ // order: always a node with most edges to the earlier ones
   int left0[16],m0=nn,o[16];copy(node,node+nn,left0);for(int k=0;k<nn;k++){int bi=0,bw=-1;for(int q=0;q<m0;q++){int w=0;for(int r=0;r<k;r++)w+=mult[o[r]][left0[q]]>0;if(w>bw)bw=w,bi=q;}o[k]=left0[bi];left0[bi]=left0[--m0];}copy(o,o+nn,node);
   sfx[nn]=0;for(int k=nn-1;k>=0;k--){na[k]=0;for(int r=0;r<k;r++)if(mult[node[r]][node[k]])na[k]|=1u<<r;sfx[k]=sfx[k+1]+__builtin_popcount(na[k]);}
   unsigned cm[5]={0};label(0,0,0,10,cm);}return;}
 for(int i=from;i<=40-left;i++){int d=0;for(int a=0;a<8;a++)d+=mult[a][8+i];for(u64 s=S;s;s&=s-1)d+=mult[8+__builtin_ctzll(s)][8+i];sub(i+1,left-1,S|1ull<<i,ff+d);}}
int main(int c,char**v){E=atoi(v[1]);cnt=c==3;if(c>3)PT=atoi(v[2]),NP=atoi(v[3]);vector<int>oo(128,-1);for(int x=0;x<128;x++)if(g(x)==x){oo[x]=fx.size();fx.push_back(x);}for(int x=0;x<128;x++)if(oo[x]<0){oo[x]=oo[g(x)]=oo[g(g(x))]=8+rep.size();rep.push_back(x);}
 for(int x=0;x<128;x++)VO[oo[x]]|=(B)1<<x;
 // mult = number of edge orbits between two nodes (counted from a free representative; fixed-fixed: the fixed edges)
 long tot=0;for(int i=0;i<8;i++)for(int b=0;b<7;b++){int y=fx[i]^(1<<b);if(oo[y]<8)mult[i][oo[y]]=1;}
 for(int i=0;i<40;i++)for(int b=0;b<7;b++){int q=oo[rep[i]^(1<<b)];mult[8+i][q]++;if(q<8)mult[q][8+i]++;}
 for(int a=0;a<48;a++)for(int b=0;b<=a;b++){assert(mult[a][b]==mult[b][a]);tot+=mult[a][b];}assert(tot==152);
 {int p[7]={0,1,2,3,4,5,6};set<vector<int>>S;do for(int t=0;t<128;t++){auto h=[&](int x){int y=0;for(int i=0;i<7;i++)if(x>>i&1)y|=1<<p[i];return y^t;};bool a=true,b=true;for(int x=0;x<128&&(a||b);x++){int l=h(g(x)),r=g(h(x));if(l!=r)a=false;if(l!=g(r))b=false;}if(a||b){vector<int>q(40);for(int i=0;i<40;i++)q[i]=oo[h(rep[i])]-8;S.insert(q);}}while(next_permutation(p,p+7));
  for(auto&q:S){array<array<u64,256>,5>t;for(int b=0;b<5;b++)for(int m=0;m<256;m++){u64 r=0;for(int j=0;j<8;j++)if(m>>j&1)r|=1ull<<q[8*b+j];t[b][m]=r;}tab.push_back(t);}}
 // 40 <= FB = 16+7E-2FF <= 7(40-E)-184, FF >= 6
 for(int f=6;f<200;f++){int FB=16+7*E-2*f;if(FB>=40&&FB<=7*(40-E)-184){if(!FFmin)FFmin=f;FFmax=f;}}
 sub(0,E,0,0);if(fflush(stdout))return 5;fprintf(stderr,"E %d FF %d..%d group on orbits %zu sets %ld canonical %ld configurations %ld\n",E,FFmin,FFmax,tab.size(),nsets,ncanon,ncfg);}
