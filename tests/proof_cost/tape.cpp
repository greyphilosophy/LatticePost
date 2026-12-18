// Exhaustive search of the computed-output branch of the conditional machine.
// Compile with c++ -O3 -std=c++17. Arguments: theorem input, budget, output file.
// Work is partitioned by first instruction. The output is sorted and deduplicated.
#include <array>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <map>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
#include <stdexcept>
using namespace std;
using u64=uint64_t;
using Hits=map<string,pair<unsigned,string>>;
struct Stat {
    u64 simulated=0, over=0, shortout=0, longout=0;
    Hits hits;
    void merge(const Stat& s){
        simulated+=s.simulated; over+=s.over; shortout+=s.shortout; longout+=s.longout;
        for (auto &p:s.hits) {
            auto a=hits.emplace(p);
            if (!a.second && p.second<a.first->second) a.first->second=p.second;
        }
    }
};
static string aux;
static const string ops="><+-,.[]";
struct Search {
    int n, first;
    int jump[19]={}, stack[19]={};
    char code[19]={};
    unsigned char cells[1024]={};
    Stat stat;
    // A tape twice as wide as the step cap suffices. For small code the
    // cap may be large. Allocate only the part actually visited then.
    void execute(u64 limit) {
        ++stat.simulated;
        int pc=0;
        int64_t pos=512, lo=512, hi=512;
        size_t input=0;
        string out;
        u64 time=0;
        vector<unsigned char> right,left;
        while (pc<n && time<limit) {
            ++time;
            switch (code[pc]) {
                case '>': ++pos; ++pc; if(pos>hi) hi=pos; continue;
                case '<': --pos; ++pc; if(pos<lo) lo=pos; continue;
                default: break;
            }
            unsigned char* cell;
            if (0<=pos && pos<1024) cell=cells+pos;
            else {
                auto& bank=pos<0?left:right;
                const size_t k=pos<0?size_t(-1-pos):size_t(pos-1024);
                if(k>=bank.size()) bank.resize(k+1);
                cell=&bank[k];
            }
            switch(code[pc]) {
                case '+': ++*cell;break;
                case '-': --*cell;break;
                case ',': *cell=input<aux.size()?(unsigned char)aux[input++]:0;break;
                case '.': time+=7;out.push_back((char)*cell);break;
                case '[':
                    if (!*cell) pc=jump[pc];
                    else if(jump[pc]==pc+1 || (jump[pc]==pc+2 && code[pc+1]=='.')){
                        // Repeating [] or [.] on a nonzero cell cannot halt.
                        time=limit+1;
                    }
                    break;
                case ']': if (*cell) pc=jump[pc];break;
                default: throw logic_error("bad opcode");
            }
            ++pc;
        }
        fill(cells+max<int64_t>(0,lo),cells+min<int64_t>(1024,hi+1),0);
        if (pc!=n || time>limit) {++stat.over;return;}
        if (out.size()<=4) {++stat.shortout;return;}
        ++stat.longout;
        unsigned lg=0;while ((1ull<<lg)<time) ++lg;
        pair<unsigned,string> witness{unsigned(1+3*n+lg),string(code,n)};
        auto p=stat.hits.emplace(out,witness);
        if (!p.second && witness<p.first->second) p.first->second=witness;
    }
    void gen(int k,int depth,int dots,bool loopDot,bool write,u64 limit) {
        if(n-k<depth) return;
        if(k==n) {
            // A dot outside all loops executes at most once. No initially
            // nonzero cell exists without +, - or input.
            if(dots>=5 || (loopDot && write)) execute(limit);
            return;
        }
        if(!loopDot && dots<5 && n-k==depth) return;
        for(int j=k==0?first:0;j<(k==0?first+1:8);++j) {
            char c=ops[j]; code[k]=c;
            if(c=='[') {
                if(n-k<depth+2) continue;
                stack[depth]=k;
                gen(k+1,depth+1,dots,loopDot,write,limit);
            } else if(c==']') {
                if(!depth) continue;
                int q=stack[depth-1];
                jump[q]=k; jump[k]=q;
                gen(k+1,depth-1,dots,loopDot,write,limit);
                stack[depth-1]=q;
                jump[q]=k;
            } else {
                gen(k+1,depth,dots+(c=='.'),loopDot||(depth>0&&c=='.'),
                    write||c=='+'||c=='-'||c==',',limit);
            }
        }
    }
};
static string hexify(const string& s) {
    ostringstream f;f<<hex<<setfill('0');
    for(unsigned char c:s) f<<setw(2)<<unsigned(c);
    return f.str();
}
int main(int argc,char** argv){
    if(argc!=4) return 2;
    ifstream a(argv[1],ios::binary);if(!a) return 2;
    aux=string((istreambuf_iterator<char>(a)),{});
    int bound=stoi(argv[2]); if(bound!=45) return 2;
    Stat all;
    for(int n=1;1+3*n+6<=bound;++n) {
        const u64 cap=1ull<<(bound-1-3*n);
        array<Search,8> g{};vector<thread> threads;
        for(int i=0;i<8;++i) {
            g[i].n=n;g[i].first=i;
            threads.emplace_back([&g,i,cap](){g[i].gen(0,0,0,false,false,cap);});
        }
        for(auto& th:threads) th.join();
        Stat cur;
        for(auto& z:g) cur.merge(z.stat);
        cerr<<"n="<<n<<" cap="<<cap<<" executed="<<cur.simulated<<" timeout="<<cur.over
            <<" short="<<cur.shortout<<" long="<<cur.longout<<" distinct="<<cur.hits.size()<<endl;
        all.merge(cur);
    }
    ofstream file(argv[3]); if(!file) return 2;
    u64 mx=0;
    for(auto &q:all.hits){
        file<<hexify(q.first)<<" "<<q.second.first<<" "<<q.second.second<<"\n";
        mx=max(mx,u64(q.first.size()));
    }
    file.close();
    if(!file) return 2;
    cerr<<"bound="<<bound<<" executed="<<all.simulated<<" long="<<all.longout
        <<" distinct="<<all.hits.size()<<" max_bytes="<<mx<<endl;
}
