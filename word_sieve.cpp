// A finite obstruction to packing by the single coordinate x - q*y.
// Build with g++ -O3 -std=c++17 word_sieve.cpp -o word_sieve
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
using Words = std::vector<Word>;
using Scores = std::vector<std::int16_t>;

bool can_append_one(Word x, int q) {
    return (x & (Word(1) | (Word(7) << (q-2)))) == 0;
}

Words extend(const Words& states, int q) {
    Words next;
    for (Word x : states) {
        for (int b = 0; b <= 1; ++b) {
            if (b && !can_append_one(x, q)) continue;
            const Word y = 2*x+b;
            next.push_back(y);
        }
    }
    return next;
}

int locate(const Words& states, Word x) {
    auto it = std::lower_bound(states.begin(),states.end(),x);
    return it == states.end() || *it != x ? -1 : int(it - states.begin());
}

Words prune(const Words& states, int length, int q, int target) {
    const int n = states.size(), width = q*q - length;
    const Word mask = (Word(1) << length) - 1;
    std::vector<std::array<int,2>> edge(n);
    std::vector<int> reverse(n), count(n);
    for (int i = 0; i < n; ++i) {
        Word x = states[i], r = 0;
        for (int j = 0; j < length; ++j) {
            int digit = (x >> j) & 1;
            r = 2*r + digit;
            count[i] += digit;
        }
        reverse[i] = locate(states,r);
        assert(reverse[i] >= 0);
        edge[i][0] = locate(states,2*x & mask);
        edge[i][1] = can_append_one(x,q) ? locate(states,(2*x+1) & mask) : -1;
    }

    // Maximal number of additional ones on each right extension.
    // Missing paths get a score so low that they cannot survive a test.
    // For large automata sample only a symmetric set of splits.
    const int stride = n > 100000 ? q : 1;
    std::vector<Scores> score(width+1);
    Scores prev(n+1,0), next(n+1,0);
    prev[0] = next[0] = -10000;
    for (int t = 0; t <= width; ++t) {
        if (t % stride == 0 || (width-t) % stride == 0) score[t] = prev;
        if (t == width) break;
        for (int i = 0; i < n; ++i)
            next[i+1] = std::max<int>(prev[1+edge[i][0]],1+prev[1+edge[i][1]]);
        prev.swap(next);
    }
    Words survivors;
    for (int i = 0; i < n; ++i) {
        bool keep = true;
        for (int t = 0; t <= width; t += stride) {
            int u = width - t;
            if (count[i]+score[t][1+i]+score[u][1+reverse[i]] < target ||
                count[i]+score[u][1+i]+score[t][1+reverse[i]] < target) {
                keep = false;
                break;
            }
        }
        if (keep) survivors.push_back(states[i]);
    }
    return survivors;
}

bool verify(int k) {
    int q=k+1, length=q+1;
    int target = q*q + 2 - (3*k*k + 7*k + 8 + 3)/4;
    Words states{0};
    for (int l = 0; l < length; ++l) states = extend(states,q);
    int passes=0;
    std::cout << "k " << k << "   target " << target << "   initial " << states.size();
    while (!states.empty()) {
        auto next = prune(states,length,q,target);
        ++passes;
        std::cout << " " << next.size() << std::flush;
        if (next.size() == states.size()) return false;
        states.swap(next);
    }
    std::cout << "   passes " << passes << std::endl;
    return true;
}

// A separate, positive construction using the low word at k = 22.
bool exceptional_word() {
    const std::array<int,22> pattern = {
        8,10,12,14,24,26,28,39,41,43,45,53,55,57,59,70,72,74,84,86,88,90
    };
    auto low = [&](int z) {
        return std::find(pattern.begin(),pattern.end(),(z % 531) % 91) != pattern.end();
    };
    int total = 0, minimum = 529;
    for (int i = 0; i < 531; ++i) {
        if (low(i)) {
            ++total;
            for (int d : {1,22,23,24}) if (low(i+d)) return false;
        }
        int count = 0;
        for (int j = 0; j < 529; ++j) count += low(i+j);
        minimum = std::min(minimum,count);
    }
    std::cout << "k 22   low residues " << total << "   minimum " << minimum << std::endl;
    return total == 128 && minimum == 127;
}

int main() {
    if (!exceptional_word()) return 1;
    for (int k : {8,10,12,14,16,20,28}) {
        if (!verify(k)) return 1;
    }
    std::cout << "All seven obstructions and the k = 22 word verified." << std::endl;
}
