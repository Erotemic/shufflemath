// clean traces q_J of M0 T M1 T^-1, M = tensor over piles of sum_k w_k (freeze k random cards, rest uniform); 2x2 table of 25
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
using namespace std; typedef long double D; const int JM=8;
D ch(int n,int k){ if(k<0||k>n) return 0; D r=1; for(int i=0;i<k;i++) r=r*(n-i)/(i+1); return r;}
D C[60][60], fact[60], inv[60][60]; // inv[n][k]=1/(n)_k
int main(int c,char**v){ int K=atoi(v[1]); vector<D> w0(K+1),w1(K+1);
 for(int i=0;i<=K;i++){w0[i]=strtold(v[2+i],0);w1[i]=strtold(v[3+K+i],0);}
 for(int n=0;n<60;n++)for(int k=0;k<60;k++){C[n][k]=ch(n,k); D r=1;for(int i=0;i<k;i++) r*= n-i>0? 1.0L/(n-i):0; inv[n][k]=r;}
 fact[0]=1; for(int i=1;i<60;i++)fact[i]=fact[i-1]*i;
 D tr[JM+1]={0};
 // R[ij]: frozen by rows in cell, Q[ij]: by columns, d[ij] both
 #pragma omp parallel for collapse(4) schedule(dynamic) reduction(+:tr[:JM+1])
 for(int r0=0;r0<=K;r0++)for(int r1=0;r1<=K;r1++)for(int r2=0;r2<=K;r2++)for(int r3=0;r3<=K;r3++){
  if(r0+r1>K||r2+r3>K) continue; int R[4]={r0,r1,r2,r3};
  D pr=w0[r0+r1]*w0[r2+r3]*C[25][r0]*C[25][r1]/C[50][r0+r1]*C[25][r2]*C[25][r3]/C[50][r2+r3]; if(pr==0) continue;
  for(int q0=0;q0<=K;q0++)for(int q2=0;q0+q2<=K;q2++)for(int q1=0;q1<=K;q1++)for(int q3=0;q1+q3<=K;q3++){
   int Q[4]={q0,q1,q2,q3}; D pq=pr*w1[q0+q2]*w1[q1+q3]/(C[50][q0+q2]*C[50][q1+q3]); if(pq==0) continue;
   int d[4]; for(d[0]=0;d[0]<=min(r0,q0);d[0]++)for(d[1]=0;d[1]<=min(r1,q1);d[1]++)for(d[2]=0;d[2]<=min(r2,q2);d[2]++)for(d[3]=0;d[3]<=min(r3,q3);d[3]++){
    D p=pq; int t[4],dd=0; for(int i=0;i<4;i++){p*=C[R[i]][d[i]]*C[25-R[i]][Q[i]-d[i]]; t[i]=25-R[i]-Q[i]+d[i]; dd+=d[i];}
    int g0=q0+q1-d[0]-d[1], g1=q2+q3-d[2]-d[3], h0=r0+r2-d[0]-d[2], h1=r1+r3-d[1]-d[3]; // g: column-frozen only, in row pile
    int n0=50-r0-r1,n1=50-r2-r3,m0=50-q0-q2,m1=50-q1-q3;
    D P[JM+1]={0};
    // sums over row totals: A[x][y][z] = free cards by row0,row1,col0 (col1 = x+y-z)
    for(int a=0;a<=JM;a++)for(int b=0;a+b<=JM;b++)for(int e=0;a+b+e<=JM;e++)for(int f=0;a+b+e+f<=JM;f++){
     int s=a+b+e+f; D z=C[t[0]][a]*C[t[0]][a]*fact[a]*C[t[1]][b]*C[t[1]][b]*fact[b]*C[t[2]][e]*C[t[2]][e]*fact[e]*C[t[3]][f]*C[t[3]][f]*fact[f];
     D X[JM+1]={0},Y[JM+1]; X[0]=1; // multiply four one-parameter sums
     auto mul=[&](int g,int n,int base){ for(int j=0;j<=JM;j++)Y[j]=0; for(int k=0;k<=g&&k<=JM;k++){D c=C[g][k]*inv[n][base+k]; for(int j=0;j+k<=JM;j++)Y[j+k]+=X[j]*c;} for(int j=0;j<=JM;j++)X[j]=Y[j];};
     mul(g0,n0,a+b);mul(g1,n1,e+f);mul(h0,m0,a+e);mul(h1,m1,b+f);
     for(int j=0;j+s<=JM;j++)P[j+s]+=z*X[j]; }
    for(int k=0;k<=dd&&k<=JM;k++)for(int j=0;j+k<=JM;j++)tr[j+k]+=p*C[dd][k]*P[j]*fact[j+k];
   }}}
 D q[JM+1]; for(int J=0;J<=JM;J++){q[J]=tr[J]; for(int i=0;i<J;i++)q[J]-=C[J][i]*q[i]; printf("%.12Lg ",q[J]);} puts("");}
