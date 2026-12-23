// Independent deletion audit. Compile: g++ -O3 -std=c++17 audit.cpp -o audit
#include <iostream>
#include <cassert>
#include <map>
#include <cstdint>
#include <algorithm>
using namespace std;
using M=uint32_t;
constexpr M bit(int i){return M(1)<<i;}
int first(M a){return __builtin_ctz(a);}
int pop(M a){return __builtin_popcount(a);}
constexpr M all=bit(18)-1;
int rot(int v){return v/6*6+(v+1)%6;}
int chord(int v){return v/6*6+(v+3)%6;}
int cross(int v){return (chord(v)+6)%18;}
int change(int v,int d){return v/6*6+(v+d)%6;}
M to[18],fromV[18],out[18];
long long checked=0,total=0,proper=0,emptysets=0,fullsets=0,fail=0;
map<int,long long> one,hist;
map<M,long long> eight;
int lastDelete=-1;
// Enumerate positive, simple alternating paths in this induced graph.
void grow(int start,int v,M used,int last){
    if(v%3==last)return;
    for(M m=out[v]&~used;m;m&=m-1){
        int w=first(m);
        to[start]|=bit(w);
        fromV[w]|=bit(start);
        grow(start,w,used|bit(w),v%3);
    }
}
M expected[7],found[7];
int nfound;
// Branch on one uncovered vertex. Later branches exclude earlier choices,
// so a kernel with multiple absorbers of the same vertex is counted once.
int enumerate(M freeSet,M need,M chosen){
    if(!need){
        if(lastDelete>=0){assert(nfound<7);found[nfound++]=chosen;}
        return 1;
    }
    M candidates=freeSet & (to[first(need)]|bit(first(need)));
    int count=0;
    while(candidates){
        int x=first(candidates);
        candidates &= candidates-1;
        freeSet &= ~bit(x);
        count+=enumerate(freeSet&~(to[x]|fromV[x]),need&~(bit(x)|fromV[x]),chosen|bit(x));
    }
    return count;
}
void test(M U,M opt,int weight){
    ++checked; total+=weight;
    fill(to,to+18,0);fill(fromV,fromV+18,0);
    for(M s=U;s;s&=s-1){
        int v=first(s);
        out[v]=U&(bit(rot(v))|bit(cross(v))|((opt&bit(v))?bit(chord(v)):0));
    }
    for(M s=U;s;s&=s-1){int v=first(s);grow(v,v,bit(v),-1);}
    lastDelete=pop(U)==17?first(all^U):-1;
    nfound=0;
    int n=enumerate(U,U,0);
    // Secondary empirical observation, checked only AFTER counting.
    bool pattern=false;
    for(M a=opt;a;a&=a-1){
        int t=first(a); // enabled odd endpoint of chain
        M predicted= M(63)<<(6*((t/6+1)%3));
        for(int k=0;k<4;++k)predicted |= bit(change(t,6-k));
        if(U==predicted || U==(predicted|bit(change(t,2))))pattern=true;
    }
    assert(n<=8 && (pattern==(n==8)));
    if(n==8)eight[U]+=weight;
    if(U==all){assert(n==0);fullsets+=weight;}
    else if(!U){assert(n==1);emptysets+=weight;}
    else {proper+=weight;if(!n)fail+=weight;hist[n]+=weight;}
    if(lastDelete>=0){
        int d=lastDelete,t=change(d,5),howmany=0;
        for(int k=0;k<5;++k)expected[howmany++]=bit(t)|bit(cross(change(d,k)));
        if(opt&bit(t))for(int k=0;k<2;++k)expected[howmany++]=bit(change(d,2))|bit(cross(change(d,k)));
        assert(n==howmany && nfound==n);
        for(int a=0;a<n;++a){
            int hits=0;
            for(int b=0;b<n;++b)hits+=(expected[a]==found[b]);
            assert(hits==1);
        }
        one[n]+=weight;
    }
}
int main(){
    // Independent choices of chords only when both endpoints survive.
    for(M U=0;U<=all;U++){
        M possible=0;
        for(int v=1;v<18;v+=2)if((U&bit(v))&&(U&bit(chord(v))))possible|=bit(v);
        int weight=1<<(9-pop(possible));
        for(M opt=possible;;opt=(opt-1)&possible){
            test(U,opt,weight); if(!opt)break;
        }
    }
    cout<<"Distinct labelled induced graphs checked: "<<checked<<"\nAll mask/subset pairs: "<<total
        <<"\nEmpty: "<<emptysets<<" Full: "<<fullsets<<" Nonempty proper: "<<proper
        <<"\nNonempty proper failures: "<<fail<<"\n";
    for(auto [n,v]:one)cout<<"Single deletions with "<<n<<" kernels: "<<v<<"\n";
    cout<<"All predicted single-deletion kernel sets matched.\n";
    for(auto [n,v]:hist)cout<<"Nonempty proper, "<<n<<" kernels: "<<v<<"\n";
    for(auto [u,n]:eight)cout<<"8-kernel retained set (bit mask) "<<u<<" weight "<<n<<"\n";
    assert(checked==1953125 && proper==134216704 && total==134217728 && !fail && one[5]==6912 && one[7]==2304);
}
