/* Simulated annealing for A275646, n = 6: colour the 64 vertices with M colours and minimise the number of
   colour pairs that no edge of the cube joins.
   Usage: ./anneal M SEED SECONDS MOVES_PER_RUN T_START T_END
   The partition in partition.txt came from: ./anneal 19 22 1500 400000000 0.32 0.19 (its 20th run).
   Build: cc -O3 -o anneal anneal.c -lm
   The result does not depend on this program: verify.py and the Lean file check the partition itself. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
static uint64_t s[2];
static inline uint64_t rn(){uint64_t a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static inline double ru(){return (rn()>>11)*(1.0/9007199254740992.0);}
int M,n=6,col[64],cnt[32][32];
int main(int c,char**v){M=atoi(v[1]);s[0]=atoi(v[2])*7919+1;s[1]=88172645463325252ULL;double secs=atof(v[3]);
 int best=999;clock_t st=clock();long tot=0;int hist[30]={0};
 while((clock()-st)/(double)CLOCKS_PER_SEC<secs){
  int N=1<<n;memset(cnt,0,sizeof cnt);
  for(int i=0;i<N;i++)col[i]=i<M*3?i%M:rn()%M;
  for(int i=N-1;i>0;i--){int j=rn()%(i+1);int t=col[i];col[i]=col[j];col[j]=t;}
  for(int i=0;i<N;i++)for(int k=0;k<n;k++){int j=i^(1<<k);if(i<j){cnt[col[i]][col[j]]++;cnt[col[j]][col[i]]++;}}
  for(int i=0;i<M;i++)cnt[i][i]=1000;
  int miss=0;for(int i=0;i<M;i++)for(int j=0;j<i;j++)miss+=!cnt[i][j];
  long IT=atol(v[4]);double T0=atof(v[5]),T1=atof(v[6]);int rb=miss;
  double T=T0;
  for(long it=0;it<IT;it++){ if((it&4095)==0)T=T0*pow(T1/T0,(double)it/IT);
   int a=rn()%N;int o1=col[a];int b=-1,nc;
   if(rn()&1){b=rn()%N;nc=col[b];if(nc==o1)continue;}else{nc=rn()%M;if(nc==o1)continue;}
   int d=0;
#define EDG(p,q,s) if((p)!=(q)){ if(s<0){ if(--cnt[p][q]==0)d++; cnt[q][p]--; } else { if(cnt[p][q]++==0)d--; cnt[q][p]++; } }
   for(int k=0;k<n;k++){int j=a^(1<<k);EDG(o1,col[j],-1)} col[a]=nc; for(int k=0;k<n;k++){int j=a^(1<<k);EDG(nc,col[j],1)}
   if(b>=0){for(int k=0;k<n;k++){int j=b^(1<<k);EDG(nc,col[j],-1)} col[b]=o1; for(int k=0;k<n;k++){int j=b^(1<<k);EDG(o1,col[j],1)}}
   if(d<=0||ru()<exp(-d/T)){miss+=d;if(miss<rb)rb=miss;if(!miss)break;}
   else{ int e=d;d=0; if(b>=0){for(int k=0;k<n;k++){int j=b^(1<<k);EDG(o1,col[j],-1)} col[b]=nc; for(int k=0;k<n;k++){int j=b^(1<<k);EDG(nc,col[j],1)}}
     for(int k=0;k<n;k++){int j=a^(1<<k);EDG(nc,col[j],-1)} col[a]=o1; for(int k=0;k<n;k++){int j=a^(1<<k);EDG(o1,col[j],1)} }
  }
  tot++;hist[rb<29?rb:29]++; if(rb<best){best=rb;}
  if(!miss){printf("FOUND M=%d:",M);for(int i=0;i<N;i++)printf(" %d",col[i]);puts("");break;}
 }
 printf("M=%d best=%d runs=%ld hist:",M,best,tot);for(int i=0;i<30;i++)if(hist[i])printf(" %d:%d",i,hist[i]);puts("");}
