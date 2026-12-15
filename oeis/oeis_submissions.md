# OEIS submissions: multi-peg Tower of Hanoi (Frame–Stewart / CTS paper)

Submit each item at https://oeis.org/edit ("Contribute a new sequence" or "Edit" for A143807). Upload the matching b-file for the full list. The DATA line below is cut at about 260 characters, as the OEIS requires.

Author line: _Zine El Abidine Bouneb_, Dec 03 2026

Reference to add once the paper is public: Z. E. A. Bouneb, Experimental investigation of the Frame–Stewart conjecture using configuration transition systems, preprint (2026).

---

## 1. A143807 (4 pegs): extend to a(21)

**Action:** edit A143807 and add the b-file `b143807.txt` (a(1)..a(21)). New terms a(12)..a(21):
1617066802, 2937460402, 1442154962, 47706912, 77187607256997410, 40456181993417128436, 186222437457823940850, 183475757493414426834, 37673550368254643922, 41235946456320000

**Comment to add:** a(n) = Sum c(s)^2 over the states s of the n-1 smallest discs that avoid the source and goal pegs and lie at minimal distance D from the source perfect state, where c(s) is the number of shortest paths to s; the minimal number of moves is 2D+1 (A007664). Terms a(12)-a(21) were computed by a breadth-first frontier search on a GPU, using a move budget from the Frame-Stewart number and exact lower bounds from smaller Hanoi graphs. - _Zine El Abidine Bouneb_, Dec 03 2026

---

## 2. NEW: number of geodesics between perfect states, 5 pegs

- **%N** Number of geodesics between a pair of perfect states in the Tower of Hanoi with 5 pegs and n discs.
- **%S** 1, 3, 6, 6, 342, 6570, 32598, 59994, 45954, 12150, 76962204, 41882570370, 5672071914930, 175281512672466, 1331057688943140, 3932996300996364, 4800890037936006, 2466269933375736, 462094552684206, 25124798813400
- **%O** 1,2
- **%C** The length of these geodesics is A007665(n). a(n) = Sum c(s)^2 as in A143807. In the computed range with n >= 5, a(n) has a local minimum at n = 10 and drops from n = 19 to n = 20; these are exactly the n where the Frame-Stewart recurrence has a unique optimal split.
- **%H** b-file `b_optimal_solutions_5pegs.txt` (n = 1..20)
- **%Y** Cf. A143807 (4 pegs), A007665, A182058, and the 6-peg sequence below.
- **%K** nonn,more
- **%A** _Zine El Abidine Bouneb_, Dec 03 2026

---

## 3. NEW: number of geodesics between perfect states, 6 pegs

- **%N** Number of geodesics between a pair of perfect states in the Tower of Hanoi with 6 pegs and n discs.
- **%S** 1, 4, 12, 24, 24, 4872, 431064, 14104656, 189805752, 1197273312, 3929952816, 6866011008, 6380353800, 2956046400, 535815000, 74653185853800
- **%O** 1,2
- **%C** The length of these geodesics is A182058(n). a(n) = Sum c(s)^2 as in A143807.
- **%H** b-file `b_optimal_solutions_6pegs.txt` (n = 1..16)
- **%Y** Cf. A143807, A182058, and the 5-peg sequence above.
- **%K** nonn,more
- **%A** _Zine El Abidine Bouneb_, Dec 03 2026

---

## 4. NEW: layer sizes of the Hanoi graph with 4 pegs

- **%N** Number of regular states of the Tower of Hanoi with 4 pegs and m >= n discs at distance n from a perfect state.
- **%S** 1, 3, 6, 12, 30, 30, 66, 96, 126, 210, 330, 318, 462, 816, 1032, 936, 1044, 1752, 2610, 3036, 3528, 3306, 4578, 6318, 9108, 10674, 11580, 11844, 13374, 17124, 23664, 32184, 36984, 39822, 38544, 39936, 45936, 57990, 77262, 96366, 116052, 127092, 122142
- **%O** 0,2
- **%C** The value does not depend on m once m >= n: a state at distance at most D(m) from the perfect state never moves the largest disc, where D(m) >= m is the distance from the perfect state to the first state in which the largest disc can move. Equivalently, a(n) is the number of vertices at distance n from a perfect state in the Hanoi graph H_4^m for any m >= n.
- **%H** b-file `b_layers_4pegs.txt` (n = 0..128)
- **%Y** Cf. A143807 and the sequences above.
- **%K** nonn,more
- **%A** _Zine El Abidine Bouneb_, Dec 03 2026

---

## 5. NEW: layer sizes of the Hanoi graph with 5 pegs

- **%N** Number of regular states of the Tower of Hanoi with 5 pegs and m >= n discs at distance n from a perfect state.
- **%S** 1, 4, 12, 32, 84, 232, 372, 920, 1428, 2856, 5192, 8336, 15564, 25832, 36640, 64208, 109004, 145296, 210960, 363704, 538956, 672280, 953720, 1566344, 2296732, 2748880, 3373632, 5078336, 7865580, 10719952, 12835664, 15745520, 22356924, 33459192, 46224000
- **%O** 0,2
- **%C** The value does not depend on m once m >= n: a state at distance at most D(m) from the perfect state never moves the largest disc, where D(m) >= m is the distance from the perfect state to the first state in which the largest disc can move. Equivalently, a(n) is the number of vertices at distance n from a perfect state in the Hanoi graph H_5^m for any m >= n.
- **%H** b-file `b_layers_5pegs.txt` (n = 0..35)
- **%Y** Cf. A143807 and the sequences above.
- **%K** nonn,more
- **%A** _Zine El Abidine Bouneb_, Dec 03 2026

---

## 6. NEW: layer sizes of the Hanoi graph with 6 pegs

- **%N** Number of regular states of the Tower of Hanoi with 6 pegs and m >= n discs at distance n from a perfect state.
- **%S** 1, 5, 20, 70, 220, 680, 2060, 4540, 12460, 23780, 57820, 109800, 230830, 466830, 869400, 1754530, 3245860, 5637450, 10869270, 19248930, 31457130, 56968940, 99920200
- **%O** 0,2
- **%C** The value does not depend on m once m >= n: a state at distance at most D(m) from the perfect state never moves the largest disc, where D(m) >= m is the distance from the perfect state to the first state in which the largest disc can move. Equivalently, a(n) is the number of vertices at distance n from a perfect state in the Hanoi graph H_6^m for any m >= n.
- **%H** b-file `b_layers_6pegs.txt` (n = 0..22)
- **%Y** Cf. A143807 and the sequences above.
- **%K** nonn,more
- **%A** _Zine El Abidine Bouneb_, Dec 03 2026

---
