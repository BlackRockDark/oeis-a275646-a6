/* Configurations for k = 2: all pairs {F1, F2} of colour classes that g = (123)(456) can carry to themselves in a proper complete
   29-colouring of the 7-cube, up to the symmetries of the cube that normalise <g>. F1 and F2 hold the 8 vertices fixed by g and E of the 40
   vertex orbits of size 3. Kept: no edge inside F1 or F2, an edge between them, and at least 9 edge orbits from each to the other classes.
   Usage: ./gen2 E > k2eE.cfg       one line "2 E F1 F2" per configuration, each class as 32 hexadecimal digits (bit v = vertex v)
   Build: c++ -O3 -std=c++17 -o gen2 gen2.cpp */
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 B; typedef unsigned long long u64; typedef vector<int> VI;
int pc(B x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
B bit(int v){return (B)1<<v;}
int lowb(B s){return (u64)s?__builtin_ctzll((u64)s):64+__builtin_ctzll((u64)(s>>64));}
int g(int v){int r=v&64;for(int c=0;c<2;c++){int t=v>>(3*c)&7;r|=(((t<<1)|(t>>2))&7)<<(3*c);}return r;}
B nb1[128]; B nb(B s){B r=0;for(;s;s&=s-1)r|=nb1[lowb(s)];return r;}
int main(int c,char**v){
  if(c<2){puts("usage: gen2 E");return 1;}
  int E=atoi(v[1]);
  for(int x=0;x<128;x++)for(int b=0;b<7;b++)nb1[x]|=bit(x^(1<<b));
  VI rep,fx; vector<char> seenv(128); B VO[40];
  for(int x=0;x<128;x++)if(g(x)==x)fx.push_back(x);
    else if(!seenv[x]){seenv[x]=seenv[g(x)]=seenv[g(g(x))]=1;VO[rep.size()]=bit(x)|bit(g(x))|bit(g(g(x)));rep.push_back(x);}
  // normaliser of <g>: x -> p(x) xor t with h g = g h or h g = g^2 h
  vector<array<unsigned char,128>> Nz; int p[7]={0,1,2,3,4,5,6};
  do for(int t=0;t<128;t++){
    array<unsigned char,128> h; for(int x=0;x<128;x++){int y=0;for(int i=0;i<7;i++)if(x>>i&1)y|=1<<p[i];h[x]=y^t;}
    bool a=true,b=true; for(int x=0;x<128&&(a||b);x++){int l=h[g(x)],r=g(h[x]);if(l!=r)a=false;if(l!=g(r))b=false;}
    if(a||b)Nz.push_back(h);
  } while(next_permutation(p,p+7));
  auto im=[&](auto&h,B s){B r=0;for(;s;s&=s-1)r|=bit(h[lowb(s)]);return r;};
  set<pair<B,B>> seen; long raw=0,kept=0; VI cho;
  function<void(int,int)> orb=[&](int from,int left){
    if(left){for(int i=from;i<40;i++){cho.push_back(i);orb(i+1,left-1);cho.pop_back();}return;}
    for(int m=0;m<256;m++)for(int q=0;q<1<<E;q++){
      B F[2]={0,0}; for(int i=0;i<8;i++)F[m>>i&1]|=bit(fx[i]); for(int i=0;i<E;i++)F[q>>i&1]|=VO[cho[i]];
      if(!F[0]||!F[1]||F[0]>F[1])continue;
      B n0=nb(F[0]),n1=nb(F[1]); if((n0&F[0])||(n1&F[1])||!(n0&F[1]))continue;
      bool ok=true; B U=F[0]|F[1];
      for(int z=0;z<2;z++){int out=0;for(B s=F[z];s;s&=s-1)out+=pc(nb1[lowb(s)]&~U);if(out<27)ok=false;} // 3 edges for each edge orbit
      if(!ok)continue;
      raw++; if(seen.count({F[0],F[1]}))continue;
      kept++; printf("2 %d",E); for(B x:F)printf(" %016llx%016llx",(u64)(x>>64),(u64)x); puts("");
      for(auto&h:Nz)seen.insert(minmax(im(h,F[0]),im(h,F[1])));
    }};
  orb(0,E);
  if(fflush(stdout)||ferror(stdout)){fprintf(stderr,"write error\n");return 5;}
  fprintf(stderr,"E %d normaliser %zu raw %ld configurations %ld\n",E,Nz.size(),raw,kept);
}
