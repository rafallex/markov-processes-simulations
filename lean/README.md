# Lean formalization of the secretary problem report

[![Lean proofs](https://github.com/rafallex/markov-processes-simulations/actions/workflows/lean.yml/badge.svg)](https://github.com/rafallex/markov-processes-simulations/actions/workflows/lean.yml)

This folder is a [Lean 4](https://lean-lang.org/) and [Mathlib](https://github.com/leanprover-community/mathlib4) proof of the results in [`project/Secretary_Problem_Report.pdf`](../project/Secretary_Problem_Report.pdf) (Anton Björk, Samuel Jonsson and Rafael Proença). It covers:

- the transition probabilities, derived by counting permutations;
- the Markov property;
- the transition matrix and its n = 5 example;
- Theorem 3.1;
- the Chapman–Kolmogorov computation in Section 4;
- the limit in Remark 3.2;
- the n = 100 case in Figure 1.

It also proves a stronger form of Theorem 3.1: the threshold rule is optimal among all stopping rules that decide from the relative ranks seen so far, not only among those that decide from the current state of the chain.

Beyond the report, the library proves related results on optimal stopping, the claims of the card shuffling notebook ([`CardShuffling.lean`](SecretaryProblem/CardShuffling.lean)), Pólya's theorem on random walks ([`Polya.lean`](SecretaryProblem/Polya.lean)), the chaos game that draws the fractals of the IFS notebook ([`Fractals.lean`](SecretaryProblem/Fractals.lean)), and stationary distributions of finite chains ([`Stationary.lean`](SecretaryProblem/Stationary.lean)).

Nothing is assumed. The library has no `sorry`, and every theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Building

Install [elan](https://github.com/leanprover/elan), then run this from this folder:

```
lake exe cache get
lake build
```

`lake exe cache get` downloads the compiled Mathlib, so the build only compiles the files in this folder. The toolchain is pinned in `lean-toolchain` (Lean `v4.38.0-rc2`), and Mathlib is pinned to the same tag.

## Notation

| Report | Lean |
| --- | --- |
| ranking X, uniform over permutations | `σ : Equiv.Perm (Fin n)`; position `k` is time `k + 1`, and rank `0` is the best |
| item t is a candidate | `IsCand σ (t - 1)` |
| X_t = 1 | `IsBest σ (t - 1)` |
| next candidate after t is t′ (for t < t′) | `NextCand σ (t - 1) (t' - 1)` |
| f(t) = t/n | `f n t` |
| p_{t,t′} = t/(t′(t′−1)) | `p t t'` |
| 1/t + … + 1/(n−1) | `H n t` |
| v(t) = max(f(t), g(t)) | `v n t`, `g n t` |
| t\* | `tstar n` |
| transition matrix P with threshold s | `P n s`, on the states `Fin n ⊕ Bool` (`W` = win, `L` = lose) |
| P(B \| A) | `condProb n A B` |

## Where each result is proved

### Section 2: the model ([`Permutations.lean`](SecretaryProblem/Permutations.lean), [`Basic.lean`](SecretaryProblem/Basic.lean), [`Chain.lean`](SecretaryProblem/Chain.lean))

| Report | Lean theorem |
| --- | --- |
| P(X_t = 1) = 1/n | `prob_isBest` |
| P(item t is a candidate) = 1/t | `prob_isCand` |
| Eq (1): P(X_t = 1 \| candidate at t) = t/n | `condProb_isBest` |
| Eq (2)–(3): next candidate at t′ with probability t/(t′(t′−1)) | `condProb_nextCand` |
| Rejected the best item: p_{t,L} = t/n | `condProb_noCandAfter` |
| The Markov property: conditioning on the history T₀, …, Tᵢ changes nothing | `markov_property`, `markov_property_noCandAfter`, `markov_property_isBest` |
| The same, conditioning on anything about the relative order of the first t items, which is all that is seen by time t (for the step to W, the condition must make item t a candidate) | `markov_property_local`, `markov_property_local_noCandAfter`, `markov_property_local_isBest` |
| Absorbing states: p_{W,W} = p_{L,L} = 1 | `P_absorbing` |
| Eq (4): the four formula cases out of a candidate state (next candidate or L while observing, W or L when selecting) are the conditional probabilities above; the 0 and 1 entries hold by the definition of P | `P_eq_condProb_cand`, `P_eq_condProb_obs_L`, `P_eq_condProb_sel_W`, `P_eq_condProb_sel_L` |
| Rows of P sum to 1 | `row_sum_observation`, `P_row_sum` |
| The n = 5, t\* = 2 matrix | `P_example` |

The counting goes through one bijection, `peel`. A ranking of m + 1 items is the same as two pieces of data: the rank of the last item, and the relative order of the first m items. Every probability above follows from it by induction on n.

### Section 3: the optimal strategy ([`Optimal.lean`](SecretaryProblem/Optimal.lean), [`Stopping.lean`](SecretaryProblem/Stopping.lean))

| Report | Lean theorem |
| --- | --- |
| t\* + 1 is the smallest t with 1/t + … + 1/(n−1) ≤ 1 | `tstar_spec`, `H_le_one_iff` |
| **Theorem 3.1**: v(t) = f(t) exactly when t > t\*, and f(t) < v(t) for t ≤ t\* | `optimal_strategy` |
| Backward induction, selection phase | `v_eq_f_of_tstar_lt` |
| Backward induction, observation phase | `f_lt_g_of_le_tstar`, `v_eq_g_of_le_tstar` |
| First steps of the proof: v(n) = f(n) and v(n−1) = f(n−1) | `v_self`, `v_pred` |
| No rule based on the current state beats the threshold rule | `u_le_v`, `threshold_tstar_optimal` |
| Win probability with threshold s: (s/n)(1/s + … + 1/(n−1)) for 1 ≤ s ≤ n, and 1/n for s = 0 | `winProb_eq` |
| The optimal value | `v_one_eq` |
| **Stronger form**: no rule that sees all relative ranks so far beats threshold t\*, and that rule wins with probability exactly v(1) | `threshold_optimal`, `prob_wins_le` |
| The threshold rule in the permutation model wins with the chain's probability | `prob_wins_threshold_eq_winProb` |

### Remark 3.2 and Figure 1 ([`Asymptotic.lean`](SecretaryProblem/Asymptotic.lean))

| Report | Lean theorem |
| --- | --- |
| 1/t + … + 1/(n−1) ≈ log(n/t), as the explicit bounds log(n/t) ≤ 1/t + … + 1/(n−1) ≤ log((n−1)/(t−1)) (the upper one for t ≥ 2) | `log_le_H`, `H_le_log` |
| t\* ≈ n/e, as the explicit bound n/e − 1 ≤ t\* ≤ n/e + 1 | `tstar_bounds` |
| t\*/n → 1/e | `tendsto_tstar_div` |
| Figure 1: t\* = 37 for n = 100 | `tstar_100` |
| … with win probability 0.3710… | `v_100`, `v_100_bounds` |

The 1/e ≈ 37% in Remark 3.2 is the fraction t\*/n of items to observe. The report states no limit for the win probability, but the formalization also proves that it tends to 1/e (`tendsto_v_one`, `tendsto_winProb_tstar`).

### Section 4: the numeric solution ([`Chain.lean`](SecretaryProblem/Chain.lean), [`Optimal.lean`](SecretaryProblem/Optimal.lean))

| Report | Lean theorem |
| --- | --- |
| Taking π⁽ᵏ⁾ = π⁽⁰⁾Pᵏ as the distribution after k steps, the mass in W after s + 1 (or more) steps is the win probability with threshold s | `win_after_steps`, `win_after_steps_eq` |
| The absorbing win state W: after any number of steps W stays in W, and L never reaches W | `pow_absorbing` |
| The threshold t\* maximizes the curve in Figure 1 | `win_after_steps_le_tstar`, `winProb_le_tstar` |

## Beyond the report: the win probability decreases to 1/e ([`Monotone.lean`](SecretaryProblem/Monotone.lean))

The limit 1/e is also a lower bound for every n, because the optimal win probability never increases with the number of items. The idea is to remove the worst of n + 1 items, which does not change whether the rule wins. That makes the win probability for n + 1 items a weighted average of two win probabilities for n items.

| Result | Lean theorem |
| --- | --- |
| With threshold s, w(n+1, s) = (s/(n+1)) · w(n, s−1) + (1 − s/(n+1)) · w(n, s) | `winProb_succ` |
| **Monotonicity**: v(1) never increases with n | `v_one_antitone` |
| **1/e ≤ v(1) for every n ≥ 1** | `inv_e_le_v_one` |
| The decrease is not strict: n = 2 and n = 3 both give 1/2 | `v_two`, `v_three` |

## Beyond the report: picking the second best item ([`Postdoc.lean`](SecretaryProblem/Postdoc.lean))

In the postdoc problem (Rose, 1982; Vanderbei) the goal is the *second* best item. The optimal rule rejects the first ⌊n/2⌋ items and then takes the first one that is second best so far. As in `Stopping.lean`, optimality is over all rules that see the relative ranks of the items so far.

| Result | Lean theorem |
| --- | --- |
| An item that is second best so far at time t is second best overall with probability t(t−1)/(n(n−1)) | `N_second_of_rel2` |
| For any other item at time t, that probability is at most t(n−t)/(n(n−1)) | `N_second_le` |
| Threshold s ≥ 1 wins with probability s(n−s)/(n(n−1)) | `prob_postdocRule` |
| **Postdoc problem**: threshold ⌊n/2⌋ wins with probability ⌊n/2⌋⌈n/2⌉/(n(n−1)), and no rule does better | `postdoc_optimal` |
| That probability tends to 1/4, less than the 1/e for the best item | `tendsto_postdoc`, `quarter_lt_inv_e` |

## Beyond the report: any reward for the final rank ([`RankReward.lean`](SecretaryProblem/RankReward.lean))

Picking the best item or the second best item are cases of one problem: stop at an item and get a reward q(r) that depends only on its rank r among all n items (here r = 0 is the best). This file solves it for every function q. When k items have been rejected, the relative rank of the next one is uniform on 0, …, k and independent of the past, so the optimal value follows from a recursion: take the better of stopping (`pay`) and going on (`val`).

| Result | Lean theorem |
| --- | --- |
| The next relative rank is uniform and independent of everything seen before | `E_local_mul_relRank` |
| The expected reward of an item depends on the past only through its relative rank | `E_local_mul_rk` |
| **Optimal stopping for any rank reward**: `optRule q n` earns `val q n 0` on average, and no rule that sees the relative ranks earns more | `rank_optimal` |
| Any rule that makes the better choice at each step is optimal, whatever it does in ties | `E_reward_eq_val` |
| **Symmetry**: the k-th worst item is exactly as hard to pick as the k-th best | `val_reverse` |
| q = 1 at the best item gives the secretary problem, with value v(1) | `E_reward_best`, `val_best` |
| q = 1 at the second best item gives the postdoc problem | `E_reward_second`, `val_second` |

### The best or the worst item ([`BestOrWorst.lean`](SecretaryProblem/BestOrWorst.lean))

With q = 1 for the best and for the worst item (Bayón, Fortuny Ayuso, Grau, Oller-Marcén and Ruiz, 2018), the recursion has a closed form. No new counting of permutations is needed.

| Result | Lean theorem |
| --- | --- |
| An item that is the best or worst of the first m ≥ 2 items stays so with probability m/n | `pay_extreme` |
| **Best-or-worst problem**: the optimal win probability is 2⌊n/2⌋⌈n/2⌉/(n(n−1)) | `best_or_worst_optimal`, `val_extreme` |
| **An explicit optimal rule**: reject the first ⌊n/2⌋ items, then take the first one that is the best or the worst so far | `extremeRule_optimal` |
| That is exactly twice the optimal probability for the second best item | `val_extreme_eq_two_mul` |
| It tends to 1/2 | `tendsto_extreme` |

### The expected rank is at most 4 ([`ExpectedRank.lean`](SecretaryProblem/ExpectedRank.lean))

Now make the *average rank* of the chosen item as small as possible, where rank 1 is the best. Taking the first item gives (n + 1)/2 on average, which grows with n. But there is a rule that sees only relative ranks and whose average rank is at most 4 for **every** n. Chow, Moriguti, Robbins and Samuels (1964) found the exact limit, 3.8695…; the bound 4 has a short proof, by backward induction with an explicit solution of the continuous version of the recursion. A rule that never stops counts as rank n + 1.

| Result | Lean theorem |
| --- | --- |
| An item of relative rank r among the first m has expected final rank r(n+1)/(m+1) | `pay_lin` |
| Backward induction: c(k) · (√(kn) + 1 − k) ≤ n + 1, where c(k) is the optimal expected rank after k rejections | `cost_mul_le` |
| **Expected rank at most 4**, for every n | `cost_le_four`, `expected_rank_le_four` |
| The rule `optRule (lin n) n` has the smallest expected rank of all rules that see the relative ranks, and it always stops | `expected_rank_optimal`, `optRule_last` |
| For comparison: the first item has expected rank (n + 1)/2 | `expected_rank_first` |

### The k-th best item ([`ExactRank.lean`](SecretaryProblem/ExactRank.lean))

Let p(k, n) be the best chance of stopping exactly at the k-th best of n items, over all rules that see the relative ranks, and p(k, ∞) its limit for n → ∞. Lin, Hsiau and Yao (2019) proved that p(k, n) ≥ p(k, n + 1), p(k, n) ≥ p(k + 1, n + 1) and p(k, ∞) ≥ p(k + 1, ∞), and conjectured that all three are strict. The limit inequality is strict. The other two are not always strict, but they are in a large range.

| Result | Lean theorem |
| --- | --- |
| p(k, n) is the best chance over all these rules | `bestProb_isGreatest` |
| The two inequalities for finite n | `bestProb_succ_le`, `bestProb_diag_le` |
| **The limit inequality is strict**: p(k + 1, ∞) < p(k, ∞) for every k ≥ 1 | `bestProbInf_succ_lt` |
| **Ties exist for finite n**: p(2, 3) = p(2, 4) = p(3, 4) = 1/3, and p(2, n) = p(2, n + 1) for every odd n ≥ 3 | `not_always_strict`, `bestProb_two_tie` |
| For 1 ≤ k ≤ n, p(k, n + 1) < p(k, n) if (k − 1)(k − 2) > 2(n − 2) | `bestProb_succ_lt` |
| For 1 ≤ k ≤ n, p(k + 1, n + 1) < p(k, n) if (n − k)(n − k − 1) > 2(n − 2) | `bestProb_diag_lt` |

The proof starts from the comparison Lin, Hsiau and Yao use for the weak inequalities: add a worthless item at a random place, and compare a player who knows that place with one who does not. Here the item is a new best one, and the proof measures what knowing its place is worth (`gap_succ`). For the limit, this value stays above a positive bound that does not depend on n (`explicit_gap`).

### All ties for the three best ranks ([`Ties.lean`](SecretaryProblem/Ties.lean))

When exactly is p(k, n + 1) = p(k, n)? For k ≤ 3 this file gives the complete answer.

| Result | Lean theorem |
| --- | --- |
| The best item: only for n = 2 | `bestProb_one_eq_iff` |
| The second best item: exactly for odd n | `bestProb_two_eq_iff` |
| **The third best item**: only for n = 4 | `bestProb_three_eq_iff` |
| p(k + 1, n + 1) = p(k, n) exactly if p(j, n + 1) = p(j, n) for j = n + 1 − k | `bestProb_diag_eq_iff` |

For k = 1 a tie forces a sum of consecutive reciprocals 1/a + … + 1/b to be 1, and for k = 3 it forces such a sum to be 1/2. A power of 2 always survives in the denominator, so only 1/1 and 1/2 themselves are possible (`H_ne_one`, `H_ne_half`).

Much of this builds on earlier work. Bruss ([2019](https://arxiv.org/abs/1905.05611), Theorem 5.1) proved the case k = 1 with the same argument about powers of 2. The case k = 2 follows from the known formula for p(2, n), and Bayón et al. ([2018](https://arxiv.org/abs/1706.07185)) note the same ties for picking the best or the worst item. For k = 3 the optimal rule, with its threshold at 1/2, is due to Lin, Hsiau and Yao ([2019](https://arxiv.org/abs/1701.00052)); the list of ties is derived here. The fact about reciprocals is a special case of a theorem of Erdős and Niven (1946). For k ≥ 4 the full list of ties is open.

### An exact criterion for ties ([`TieCriterion.lean`](SecretaryProblem/TieCriterion.lean))

For every 1 ≤ k ≤ n, this file says exactly when the two inequalities are strict. At item j with relative rank r, compare the chance of winning by stopping, a quotient of binomial coefficients (`stopChance`), with the chance of winning by going on (`goOn`).

| Result | Lean theorem |
| --- | --- |
| **p(k + 1, n + 1) < p(k, n)** if and only if, at some item, knowing whether an added best item has already come would reverse the decision | `bestProb_diag_lt_iff` |
| **p(k, n + 1) < p(k, n)** if and only if the same holds for an added worst item | `bestProb_succ_lt_iff` |
| The value of going on satisfies the usual backward recursion | `goOn_pred`, `goOn_last` |

Reversing the decision means that one choice is strictly better if the added item has come, and the other is strictly better if it has not. The proof uses that the terms of the recursion for the value of this knowledge are minima of nonnegative numbers (`term_eq_min`). The criterion needs the values for n items only, but it does not list the ties for k ≥ 4, which is still open.

### Any reward and any set of ranks ([`RewardTies.lean`](SecretaryProblem/RewardTies.lean))

The criterion does not depend on aiming at a single rank. Let stopping at the k-th best item earn any real number g(k), and never stopping earn 0. Picking one of the s best items (the problem of Gusein-Zade), or an item from any set T of ranks, is the case where g is 1 on these ranks and 0 elsewhere. Assume that the worst of n + 1 items is worth nothing: g(n + 1) = 0.

| Result | Lean theorem |
| --- | --- |
| One more item never raises the best expected reward | `bestReward_succ_le` |
| **It lowers it strictly** if and only if, at some item, knowing whether an added worst item has already come would reverse the decision | `bestReward_succ_lt_iff` |
| The same for the best chance of picking an item from a set of ranks | `bestProbIn_succ_le`, `bestProbIn_succ_lt_iff` |
| These values are the best over all rules that see the relative ranks | `bestReward_isGreatest`, `bestProbIn_isGreatest` |

The proof is the one for a single rank, plus one new step: whatever the reward is, there is always a relative rank at which going on is right (`exists_pay_le`).

### The fourth best item ([`FourthBest.lean`](SecretaryProblem/FourthBest.lean))

For k = 4 the criterion turns ties into integer points on a cubic curve.

| Result | Lean theorem |
| --- | --- |
| **No tie unless 3 divides n + 1**: otherwise p(4, n + 1) < p(4, n), for n ≥ 4 | `bestProb_four_lt` |
| **A tie gives an integer point**: if p(4, n + 1) = p(4, n), then n + 1 = 3c and 8a³ − 27a²c + 36c³ − 12a² + 81ac − 102c² − 20a + 36c = 0 for an integer a with 3c/2 ≤ a < 2c | `bestProb_four_tie` |
| There is a tie at n = 5, from a = 3 and c = 2 | `bestProb_four_five` |

The curve is smooth of genus one, so Siegel's theorem gives only finitely many integer points, and hence only finitely many ties for k = 4. That last step is not formalized. Whether n = 5 is the only tie is open.

### The k-th best item for large n ([`TieCurve.lean`](SecretaryProblem/TieCurve.lean))

For every k ≥ 5 a tie at a large n gives an integer point on an explicit curve.

| Result | Lean theorem |
| --- | --- |
| **A tie gives an integer point**: if k = m + 3 ≥ 5, n ≥ 120k and p(k, n + 1) = p(k, n), then an explicit polynomial equation of degree m + 2 has a solution in natural numbers u and d ≥ 2 with u + d = n + 1 − k | `bestProb_tie_curve` |
| For k = 5 and n ≥ 600 a tie gives an integer f with (5f − 2(n − 1))² + 4 = 5f² | `bestProb_five_tie` |
| The value of going on near the end, as long as exactly the ranks k and k − 1 are worth taking | `goOn_late` |

Siegel's theorem on integral points then leaves only finitely many ties for each k ≥ 6. That last step is not formalized.

### The cube-root law ([`CubeRoot.lean`](SecretaryProblem/CubeRoot.lean))

For middle ranks p(k, n) tends to zero. Móri (1988) found the rate: a constant times (k(n − k)/n)^(−1/3) when k and n − k both tend to infinity. This file proves bounds of that order with explicit constants, for every n. Below, v = k(n + 1 − k)/(n + 1).

| Result | Lean theorem |
| --- | --- |
| **Cube-root law**: v^(−1/3)/64 ≤ p(k, n) ≤ 2v^(−1/3) for 1 ≤ k ≤ n | `bestProb_cube_root` |
| For the upper bound: an item seen with d ≥ 1 places to go is rarely exactly the k-th best | `pay_only_le` |
| For the lower bound: stopping only at relative ranks near the expected one wins often enough | `val_ge` |

## Beyond the report: Bruss's odds theorem ([`Odds.lean`](SecretaryProblem/Odds.lean))

Bruss's odds theorem (2000) generalizes the secretary problem. There are n independent events, event k happens with probability p_k, and the goal is to stop on the last one that happens. Sum the odds r_k = p_k/(1 − p_k) from the end, and stop at the first event from the last index s\* where that sum reaches 1. The secretary problem is the case p_k = 1/k (item k is the best so far).

The file proves the full theorem, in the product model on outcomes `Fin n → Bool`: the odds rule is optimal among all stopping rules that decide from the events seen so far. It assumes 0 ≤ p_k ≤ 1, with p_k < 1 except for the first event, which may be certain, as in the secretary problem.

| Result | Lean theorem |
| --- | --- |
| The outcome probabilities sum to 1 | `sum_weight` |
| Stopping at the first event from index s wins with probability P(exactly one event from s on) = Σ_k p_k Π_{j≠k} (1 − p_j) | `prob_winThreshold` |
| Odds form: that probability is (Π (1 − p_j))(Σ r_j) | `W_eq_Q_mul_R` |
| Moving the threshold from s to s + 1 changes it by p_s · Π_{j>s}(1 − p_j) · (1 − Σ_{j>s} r_j) | `W_sub_W_succ` |
| No threshold beats the odds threshold s\* | `W_le_W_oddsThreshold`, `prob_winThreshold_le_oddsThreshold` |
| **Odds theorem**: no stopping rule that cannot see the future beats the odds threshold rule | `prob_wins_le`, `odds_theorem` |
| Its win probability, (Π_{j≥s\*}(1 − p_j))(Σ_{j≥s\*} r_j) | `odds_theorem_value` |

### Bruss's 1/e lower bound ([`OddsBound.lean`](SecretaryProblem/OddsBound.lean))

If the odds of all the events add up to at least 1, or the first event is certain, the odds rule wins with probability at least 1/e, whatever the individual p_k are (Bruss, 2003). The secretary problem is the case p_1 = 1. The proof uses 1 − p_k ≥ e^(−r_k) and e^y ≥ 1 + y.

The constant cannot be improved, even when no event is certain: with m + 1 events of probability 1/(m + 1), the best win probability is (1 + 1/m)^(−m), which tends to 1/e.

| Result | Lean theorem |
| --- | --- |
| Π_{j≥t}(1 − p_j) ≥ e^(−Σ_{j≥t} r_j) | `exp_neg_R_le_Q` |
| **Bruss's bound**: if Σ r_k ≥ 1 or p_1 = 1, the odds rule wins with probability ≥ 1/e | `exp_neg_one_le_W`, `prob_odds_rule_ge_inv_e` |
| **The constant 1/e is optimal**: for every c > 1/e there are events with p_k < 1 and Σ r_k ≥ 1 where every rule wins with probability < c | `inv_e_optimal` |

### The sharp bound when total odds are at least one

For n independent trials with total odds at least one, the smallest possible optimal win probability is **(n/(n + 1))ⁿ**. This is [Allaart and Islas, Theorem 2.2](https://arxiv.org/abs/1511.02211). The Lean proof also covers a certain first trial, as in the secretary problem.

Sum the odds backward until they first reach one, at trial s. Write b for the sum strictly after s and Q for the probability of no successes after s. Starting at s wins with probability

$$W_s = Q\big[p_s + (1-p_s)b\big].$$

Since b < 1, reducing the success probability at s can only reduce this value. Reduce its odds to 1 − b, just enough to bring the sum to one. The resulting win probability is Q/(2 − b). This argument also works when p_s = 1.

The reciprocal (2 − b)/Q is a product of n factors. Use 1 before s, 2 − b at s, and 1 + r_j after s. Their sum is n + 1, so AM–GM bounds the product by (1 + 1/n)ⁿ. Taking reciprocals gives the result.

Equal probabilities p_k = 1/(n + 1) attain the bound. Each trial contributes odds 1/n, so the optimal rule takes the first success. For three trials it wins with probability 3 × (1/4) × (3/4)² = 27/64, about 42.2%. The minimum approaches 1/e as n grows.

| Result in [`OddsBound.lean`](SecretaryProblem/OddsBound.lean) | Lean theorem |
|---|---|
| Sharp lower bound when Σ r_k ≥ 1 | `finite_odds_bound` |
| Bound on W allowing a certain first trial | `finite_odds_bound_W` |
| Tail odds and optimal starting index for equal probabilities | `unif_tail_odds`, `unif_threshold_at_one` |
| Equal probabilities attain the bound | `unif_value` |

### The secretary problem as a corollary ([`OddsSecretary.lean`](SecretaryProblem/OddsSecretary.lean))

The odds theorem gives the secretary problem back. Under a uniformly random ranking, the events "item k is a candidate" (better than every earlier item) are independent with probabilities 1/k, so the candidate pattern follows the odds model. There the odds are r_k = 1/(k − 1), their sum from s is the harmonic tail H(s), and the odds threshold rule wins with the report's probability (s/n) H(s).

| Result | Lean theorem |
| --- | --- |
| **Rényi's theorem**: the candidate events are independent, with P(item k is a candidate) = 1/k | `prob_pattern`, `prob_comp_pattern` |
| A rule wins in the odds model exactly when it stops at the best item | `wins_pattern_iff` |
| In this model the odds threshold rule's win probability is the report's (s/n) H(s) | `W_cand` |
| **Corollary**: no rule that decides from the candidates seen so far beats the probability of Theorem 3.1, and the odds rule reaches it | `secretary_of_odds`, `secretary_odds_rule` |
| For n ≥ 1, the optimal rule wins with probability ≥ (n/(n + 1))ⁿ | `finite_bound_le_secretary` |
| Bruss's bound applied to it: the optimal rule wins with probability ≥ 1/e for every n | `inv_e_le_secretary` |

`Stopping.lean` proves the stronger result for rules that see the whole relative order of the items so far. The odds threshold and t\* can differ when a harmonic tail equals 1 exactly (n = 2), but both then win with the same probability.

## Beyond the report: the prophet inequality ([`Prophet.lean`](SecretaryProblem/Prophet.lean))

A gambler sees independent rewards X_0, …, X_n one at a time and may stop once, keeping the current reward. A prophet who sees them all in advance gets E[max X_i]. The prophet inequality (Krengel, Sucheston and Garling, 1977) says a single threshold already guarantees half of that: stop at the first X_i ≥ T with T = E[max X_i]/2 (Kleinberg and Weinberg's threshold).

Unlike the other files, this one uses Mathlib's general probability theory: any probability space and any independent (`iIndepFun`) integrable real random variables. The rule gets 0 if no reward reaches T.

| Result | Lean theorem |
| --- | --- |
| The payoff splits as T · 1{stop} + Σ_i 1{no stop before i} (X_i − T)⁺ | `payoff_eq` |
| By independence, E[payoff] = T · P(stop) + Σ_i P(no stop before i) · E[(X_i − T)⁺] | `integral_payoff` |
| **Prophet inequality**: E[max X_i] ≤ 2 E[payoff] | `prophet_inequality` |

[`ProphetTight.lean`](SecretaryProblem/ProphetTight.lean) shows that the constant 2 cannot be improved. Take X_0 = 1, and X_1 = 1/ε with probability ε, else 0. The prophet gets 2 − ε, and every rule whose decision at step 0 cannot see X_1 gets exactly 1.

| Result | Lean theorem |
| --- | --- |
| A family in which all variables but one are constant is independent | `iIndepFun_of_const` |
| With X_0 = 1, a two-step rule whose decision is independent of X_1 earns P(D) + (1 − P(D)) E[X_1] | `integral_twoStep` |
| In the example the prophet gets 2 − ε and every such rule gets 1 | `integral_prophet_tight`, `tight_rule` |
| **The constant 2 is optimal**: for every c > 1/2 there are independent integrable rewards where no rule earns c · E[max] | `prophet_constant_optimal` |

## Beyond the report: one threshold for independent samples ([`MiddleThreshold.lean`](SecretaryProblem/MiddleThreshold.lean))

Draw m independent samples from [0, 1] with P(X ≤ a) = a², give x the score (x − 1/2)², and take the first sample whose score is at least θ. Which θ makes it most likely that this sample has the largest score of all? This answers [MathOverflow question 275026](https://mathoverflow.net/questions/275026/extension-of-the-secretary-problem).

| Result | Lean theorem |
| --- | --- |
| \|2X − 1\| is uniform on [0, 1], and the score is an increasing function of it | `measurePreserving_abs`, `score_le_iff` |
| For θ ≤ 1/4, the chance of success is Σ_{j=1}^m (q^(m−j) − q^m)/j with q = 2√θ | `winProb_eq_F` |
| **The best threshold**: for m ≥ 2 it is θ = p²/4, where p is the only number in (0, 1) with Σ_{j=1}^m ((m − j)/j) p^(−j) = m(1 + 1/2 + … + 1/m). Every other θ does strictly worse | `best_threshold` |
| For m = 2 the best threshold is 1/36, with chance 2/3 | `two_samples` |

## The card shuffling notebook ([`CardShuffling.lean`](SecretaryProblem/CardShuffling.lean))

This file proves the claims of [`notebooks/card_shuffling.ipynb`](../notebooks/card_shuffling.ipynb). One shuffle takes the top card and puts it back at a uniformly random position. T is the number of shuffles until the card that started at the bottom is itself taken from the top and reinserted. The proofs are about whole decks of N cards (`Perm (Fin (n + 1))` with N = n + 1), on any probability space with independent uniform insert positions.

| Result | Lean theorem |
| --- | --- |
| **E(T) = N · H_N** | `lintegral_T` |
| **The deck is exactly uniform once T has happened**: P(deck = σ, T ≤ t) = P(T ≤ t)/N! for every order σ | `deck_uniform_of_T_le` |
| The reason: the cards below the marked one are always in uniformly random order | `undone_invariant` |
| So after t shuffles, the probability of any set of orders is within P(T > t) of its uniform value | `abs_prob_deck_sub_le` |
| P(T > t) ≤ 2 √N e^(−t/(2N)) | `prob_T_gt_le` |
| **Mixing time**: N log N + cN shuffles bring the deck within 2e^(−c/2) of uniform | `mixing_time` |
| Independent uniform insert positions exist, so the results are not vacuous | `exists_uniformMoves` |

The uniformity argument is due to Aldous and Diaconis (1986), whose bound e^(−c) is sharper than the 2e^(−c/2) proved here.

## The random walk notebook: Pólya's theorem ([`Polya.lean`](SecretaryProblem/Polya.lean))

This file proves the theorem behind [`notebooks/random_walks_recurrence.ipynb`](../notebooks/random_walks_recurrence.ipynb). The simple random walk on ℤ^d moves to one of the 2d neighbouring points with equal probability. The results hold on any probability space with independent uniform steps.

| Result | Lean theorem |
| --- | --- |
| **Pólya's theorem**: for d ≥ 1, the walk returns to its starting point with probability 1 if and only if d ≤ 2 | `polya` |
| For d ≤ 2 it returns infinitely often, with probability 1 | `visits_infinitely_often` |
| For d ≥ 3 it returns with probability at most √(40/41) < 1 | `prob_return_le` |
| In every dimension it returns with probability at least 1/(2d) | `one_div_le_prob_return` |
| Independent uniform steps exist, so the results are not vacuous | `exists_uniformSteps` |

Recurrence: every path has at most one last visit to the origin before time N, so P(no return within N steps) · Σ_{n≤N} P(at the origin at time n) ≤ 1 (`noReturn_mul_sum_le`), and that sum diverges for d ≤ 2. For d = 2 the probabilities are the squares of those for d = 1, because x + y and x − y are independent one-dimensional walks (`pOrigin_two`).

Transience: for d ≥ 3 the function 1/√(|x|² + 40) never increases on average along the walk (`sum_potential_le`), and it is smaller at the neighbours of the origin than at the origin. This needs no Fourier analysis. The bound √(40/41) ≈ 0.988 only shows that the probability is below 1; the true value for d = 3 is about 0.34.

## The fractal notebook: the chaos game ([`Fractals.lean`](SecretaryProblem/Fractals.lean))

[`notebooks/markov_chain_and_ifs.ipynb`](../notebooks/markov_chain_and_ifs.ipynb) draws the Sierpinski triangle and Barnsley's fern by applying randomly chosen maps to a point, again and again. This file proves that the method works. The general results hold for finitely many contractions of any complete metric space, chosen independently with any positive probabilities.

| Result | Lean theorem |
| --- | --- |
| **Hutchinson's theorem** (1981): exactly one nonempty compact set A satisfies A = ⋃ f_i(A) | `existsUnique_attractor` |
| Any nonempty compact starting shape turns into A, exponentially fast in the Hausdorff distance | `dist_iterate_le`, `tendsto_iterate` |
| Every run of the chaos game approaches A exponentially fast, whatever maps are chosen | `infDist_orbit_le` |
| **The chaos game**: with probability 1, the limit points of the run are exactly the points of A, whatever the starting point | `chaos_game` |
| **The Sierpinski triangle**: started at the origin, the visited points fill out exactly the triangle, with probability 1 | `sierpinski_drawn` |
| **Barnsley's fern**: the same, with the maps and probabilities of the notebook | `fern_drawn` |
| Both fractals have area 0 | `volume_sierpinski`, `volume_fern` |
| Independent choices with the given probabilities exist, so the results are not vacuous | `exists_randomChoices` |

"Fill out exactly" means that the closure of the set of visited points is the fractal. The key step is that every finite list of maps is drawn infinitely often with probability 1 (`ae_word`), by the second Borel–Cantelli lemma.

## The stationary distribution notebook ([`Stationary.lean`](SecretaryProblem/Stationary.lean))

This file proves the theory behind [`notebooks/stationary_distributions.ipynb`](../notebooks/stationary_distributions.ipynb), for a chain on a finite set with transition matrix P (Mathlib's `rowStochastic`). A distribution π is stationary if πP = π. "Irreducible" (`Matrix.IsIrreducible`) means that every state can be reached from every other one, and "primitive" (`Matrix.IsPrimitive`) that some power of P has only positive entries.

| Result | Lean theorem |
| --- | --- |
| Every finite chain has a stationary distribution | `exists_stationary` |
| **An irreducible chain has exactly one**, and it gives every state positive probability | `existsUnique_stationary`, `stationary_pos` |
| **The notebook's method is correct**: for an irreducible chain, a vector in the null space of (P − I)ᵀ, divided by its sum, is the stationary distribution | `null_vector_eq`, `stationary_of_null_vector` |
| For an irreducible chain, the distribution averaged over the first n steps tends to π, from any start | `tendsto_average` |
| **Convergence**: for a primitive chain, the distribution after n steps tends to π, from any start | `tendsto_pow` |
| The speed: if all entries of P^k are at least δ, the distance to π shrinks by the factor 1 − \|S\|δ every k steps | `l1_pow_le` |
| Example 1: π = (1/3, 2/3) is the only stationary distribution, and the chain converges to it | `example_one` |
| Example 2, with two absorbing classes: the stationary distributions are exactly the mixtures of (1/3, 2/3, 0) and (0, 0, 1) | `example_two` |
| The three-state chain of `markov_chain_and_ifs.ipynb` converges to the uniform distribution | `three_state` |

## Notes on the proofs in the report

- **First induction step.** The proof of Theorem 3.1 states v(n−1) = f(n−1) "if n ≥ 3". The formal proof (`v_pred`) only needs n ≥ 2.
- **Hidden lemma.** The induction uses, without saying so, that 1/t + … + 1/(n−1) decreases in t. This is `H_antitone`.
- **Constant value in the observation phase.** Throughout the observation phase (1 ≤ t ≤ t\*), the optimal value is the same at every time: v(t) = (t\*/n)(1/t\* + … + 1/(n−1)) (`u_threshold_obs` with `u_threshold_tstar`).
- **Absorption time.** Section 4 reads the win probability after t\* + 1 transitions. The chain is absorbed by then, so any later step gives the same value (`win_after_steps` holds for every k ≥ s + 1).
- **Scope of the Markov property.** The report checks it for the candidate history. `markov_property_local`, `markov_property_local_noCandAfter` and `markov_property_local_isBest` show it for any information about the relative order of the first t items, which is all that is seen by time t (for the step to W, the information must make item t a candidate), so even a stopping rule that decides from all the relative ranks seen so far cannot do better (`threshold_optimal`).

## Files

| File | Contents |
| --- | --- |
| `Basic.lean` | f, p, H and the sum identities behind the row sums and the closed form |
| `Optimal.lean` | v, g, t\*, Theorem 3.1, rules based on the current state, closed forms |
| `Chain.lean` | the transition matrix, the n = 5 example, matrix powers |
| `Permutations.lean` | uniform rankings, Eq (1)–(4), the Markov property |
| `Stopping.lean` | optimality over all rules that see the relative ranks |
| `Asymptotic.lean` | the logarithm bounds, the limits and n = 100 |
| `Monotone.lean` | the win probability never increases with n, so it is at least 1/e |
| `Postdoc.lean` | the postdoc problem: picking the second best item |
| `RankReward.lean` | optimal stopping for any reward that depends on the final rank |
| `BestOrWorst.lean` | picking the best or the worst item |
| `ExpectedRank.lean` | the optimal expected rank is at most 4 for every n |
| `ExactRank.lean` | picking the k-th best item: when the chance strictly drops with n and k |
| `Ties.lean` | all ties between n and n + 1 items for the three best ranks |
| `TieCriterion.lean` | when exactly the chance strictly drops: a criterion for every k and n |
| `RewardTies.lean` | the same criterion for any reward and any set of ranks |
| `FourthBest.lean` | the fourth best item: ties are integer points on a cubic curve |
| `TieCurve.lean` | the k-th best item for k ≥ 5: ties at large n are integer points on a curve |
| `CubeRoot.lean` | the cube-root law for picking the k-th best item, with explicit constants |
| `Odds.lean` | Bruss's odds theorem |
| `OddsBound.lean` | Bruss's 1/e bound and the sharp finite bound of Allaart and Islas |
| `OddsSecretary.lean` | the secretary problem as a corollary of the odds theorem |
| `CardShuffling.lean` | the top-to-random shuffle: E(T) = N · H_N, uniformity at T, mixing time |
| `Polya.lean` | Pólya's theorem: the random walk on ℤ^d is recurrent exactly for d ≤ 2 |
| `Fractals.lean` | Hutchinson's theorem and the chaos game, for the Sierpinski triangle and Barnsley's fern |
| `Stationary.lean` | stationary distributions of finite chains: existence, uniqueness, convergence |
| `Prophet.lean` | the prophet inequality |
| `ProphetTight.lean` | the constant 2 in the prophet inequality is optimal |
| `MiddleThreshold.lean` | the best single threshold for picking the top score of m independent samples |

## License

The Lean files in this folder are released under the [MIT License](../LICENSE). The report they formalize is group work by Anton Björk, Samuel Jonsson and Rafael Proença, and it is not covered by that license (see the [License section](../README.md#license) of the repository README).
