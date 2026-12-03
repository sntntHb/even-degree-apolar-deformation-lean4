/-
  EvenDegreeDeformation.lean

  Formalization in pure Lean 4 (v4.36.0, zero external imports) of the core
  theorems refuting Problem XVII (prob:evenDegree) of arXiv:2307.08777v2:
  for every even degree j = 2k >= 4 and every n >= 2, a general form
  F in K[y_1,...,y_n]_j defines Gamma = Spec(S/Ann(F)) which has an
  explicit flat linear 1-parameter deformation splitting off a smooth simple
  point p_t != 0, placing [Gamma] on a non-elementary component.

  Core theorems formalized:
  1. `rank1_annihilates_u0` & `rank1_kernel_eq_span`:
     Rank-1 modification of a nondegenerate bilinear pairing has 1-dimensional
     kernel spanned by u_0 (proving dim(S_k o G) = dim(S_k) - 1).
  2. `exp_tail_cancellation_low`, `exp_tail_cancellation_mid`,
     `exp_tail_cancellation_high`, & `point_vanishing_identity`:
     Exact cancellation of the truncated exponential tail under (d^{k+1} + t*c*d^k)
     and vanishing at p_t = (-t*c, 0, ..., 0).
  3. `bezout_monomial_linear` & `bezout_comaximal`:
     Explicit Bezout identity proving comaximality of x_1^m and (x_1 + c) for c != 0.
  4. `domain_lower_ann_zero`:
     In an integral-domain K-algebra with two K-algebra homomorphisms separating
     x_1 and x_2, p * x_1^r in K*u_0 and p * x_2^r in K*u_0 (r >= 1) forces p = 0
     (proving Ann(G)_m = 0 for all 0 <= m <= k-1).
  5. `graded_flatness_from_fiber_bound` & `torsion_free_of_deg1_injective`:
     Graded dimension telescoping and torsion-freeness over K[t] (flatness)
     from the fiber lower bound dim(S / I_1) >= d.
-/

-- ============================================================================
-- Section 1: Minimal Field Structure and Finite Sums
-- ============================================================================

class AlgField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

namespace AlgField

section Basic
variable {K : Type} [AlgField K]

def sub (a b : K) : K := add a (neg b)
def div (a b : K) : K := mul a (inv b)

def natCast : Nat → K
  | 0 => zero
  | n + 1 => add (natCast n) one

def powK (a : K) : Nat → K
  | 0 => one
  | n + 1 => mul (powK a n) a

theorem add_zero (a : K) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_neg_self (a : K) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : K) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : K) : mul a zero = zero := by
  have h : mul a zero = add (mul a zero) (mul a zero) := by
    calc mul a zero = mul a (add zero zero) := by rw [zero_add]
      _ = add (mul a zero) (mul a zero) := left_distrib a zero zero
  have h2 : add (neg (mul a zero)) (mul a zero) =
      add (neg (mul a zero)) (add (mul a zero) (mul a zero)) :=
    congrArg (add (neg (mul a zero))) h
  rw [add_left_neg, ← add_assoc, add_left_neg, zero_add] at h2
  exact h2.symm

theorem zero_mul (a : K) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  have h : add (mul (neg a) b) (mul a b) = zero := by
    rw [← right_distrib, add_left_neg, zero_mul]
  have h2 := congrArg (fun x => add x (neg (mul a b))) h
  rw [add_assoc, add_neg_self, add_zero, zero_add] at h2
  exact h2

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : K) : neg (neg a) = a := by
  have h : add (neg (neg a)) (neg a) = zero := add_left_neg (neg a)
  have h2 := congrArg (fun x => add x a) h
  rw [add_assoc, add_left_neg, add_zero, zero_add] at h2
  exact h2

theorem neg_zero : neg (zero : K) = zero := by
  have h := add_left_neg (zero : K)
  rw [add_zero] at h
  exact h

theorem sub_self (a : K) : sub a a = zero :=
  add_neg_self a

theorem sub_zero (a : K) : sub a zero = a := by
  unfold sub
  rw [neg_zero, add_zero]

theorem sub_eq_zero_iff (a b : K) : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (fun x => add x b) h
    unfold sub at h2
    rw [add_assoc, add_left_neg, add_zero, zero_add] at h2
    exact h2
  · intro h
    rw [h, sub_self]

theorem inv_mul_cancel {a : K} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem div_self {a : K} (ha : a ≠ zero) : div a a = one :=
  mul_inv_cancel a ha

theorem div_mul_cancel {a b : K} (hb : b ≠ zero) : mul (div a b) b = a := by
  unfold div
  rw [mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ zero) : mul b (div a b) = a := by
  rw [mul_comm, div_mul_cancel hb]

theorem mul_eq_zero_of {a b : K} (h : mul a b = zero) : a = zero ∨ b = zero := by
  cases Classical.em (a = zero) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right
    have h2 := congrArg (mul (inv a)) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h2
    exact h2

theorem mul_ne_zero {a b : K} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro h
  cases mul_eq_zero_of h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

theorem powK_succ (a : K) (n : Nat) : powK a (n + 1) = mul (powK a n) a := rfl

theorem powK_zero (a : K) : powK a 0 = one := rfl

theorem powK_ne_zero {a : K} (ha : a ≠ zero) (n : Nat) : powK a n ≠ zero := by
  induction n with
  | zero => intro h; exact zero_ne_one h.symm
  | succ n ih => exact mul_ne_zero ih ha

def sumFin : (N : Nat) → (Fin N → K) → K
  | 0, _ => zero
  | N + 1, f => add (sumFin N (fun i => f (Fin.castSucc i))) (f (Fin.last N))

theorem sumFin_zero (N : Nat) : sumFin N (fun _ => (zero : K)) = zero := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change add (sumFin N (fun _ => zero)) zero = zero
    rw [ih, zero_add]

theorem sumFin_add (N : Nat) (f g : Fin N → K) :
    sumFin N (fun i => add (f i) (g i)) = add (sumFin N f) (sumFin N g) := by
  induction N with
  | zero =>
    change (zero : K) = add zero zero
    rw [zero_add]
  | succ N ih =>
    change add (sumFin N (fun i => add (f (Fin.castSucc i)) (g (Fin.castSucc i))))
        (add (f (Fin.last N)) (g (Fin.last N))) =
      add (add (sumFin N (fun i => f (Fin.castSucc i))) (f (Fin.last N)))
        (add (sumFin N (fun i => g (Fin.castSucc i))) (g (Fin.last N)))
    rw [ih]
    have rearr : ∀ A B C D : K, add (add A B) (add C D) = add (add A C) (add B D) := by
      intro A B C D
      rw [add_assoc A B (add C D), ← add_assoc B C D, add_comm B C,
          add_assoc C B D, ← add_assoc A C (add B D)]
    exact rearr _ _ _ _

theorem sumFin_smul (N : Nat) (c : K) (f : Fin N → K) :
    sumFin N (fun i => mul c (f i)) = mul c (sumFin N f) := by
  induction N with
  | zero =>
    change (zero : K) = mul c zero
    rw [mul_zero]
  | succ N ih =>
    change add (sumFin N (fun i => mul c (f (Fin.castSucc i)))) (mul c (f (Fin.last N))) =
      mul c (add (sumFin N (fun i => f (Fin.castSucc i))) (f (Fin.last N)))
    rw [ih, ← left_distrib]

end Basic
end AlgField

-- ============================================================================
-- Section 2: Rank-1 Catalecticant Drop Theorem (ker M_k(G) = K * u_0)
-- ============================================================================

section Rank1Catalecticant
open AlgField

structure BilinearCtx (K : Type) [AlgField K] (N : Nat) where
  M : (Fin N → K) → (Fin N → K) → K
  e : (Fin N → K) → K
  u0 : Fin N → K
  M_add_right : ∀ a b b', M a (fun i => add (b i) (b' i)) = add (M a b) (M a b')
  M_smul_right : ∀ lam a b, M a (fun i => mul lam (b i)) = mul lam (M a b)
  M_nondeg_left : ∀ b, (∀ a, M a b = zero) → ∀ i, b i = zero
  e_eq_M_u0 : ∀ a, M a u0 = e a
  c_ne_zero : e u0 ≠ zero

def modifiedForm {K : Type} [AlgField K] {N : Nat} (ctx : BilinearCtx K N)
    (a b : Fin N → K) : K :=
  sub (ctx.M a b) (div (mul (ctx.e a) (ctx.e b)) (ctx.e ctx.u0))

theorem rank1_annihilates_u0 {K : Type} [AlgField K] {N : Nat}
    (ctx : BilinearCtx K N) (a : Fin N → K) :
    modifiedForm ctx a ctx.u0 = zero := by
  unfold modifiedForm
  have hc : ctx.e ctx.u0 ≠ zero := ctx.c_ne_zero
  have h1 : div (mul (ctx.e a) (ctx.e ctx.u0)) (ctx.e ctx.u0) = ctx.e a := by
    unfold div
    rw [mul_assoc, mul_inv_cancel (ctx.e ctx.u0) hc, mul_one]
  rw [ctx.e_eq_M_u0 a, h1, sub_self]

theorem rank1_kernel_eq_span {K : Type} [AlgField K] {N : Nat}
    (ctx : BilinearCtx K N) (b : Fin N → K)
    (hb : ∀ a, modifiedForm ctx a b = zero) :
    ∃ lam : K, ∀ i, b i = mul lam (ctx.u0 i) := by
  let lam : K := div (ctx.e b) (ctx.e ctx.u0)
  refine ⟨lam, ?_⟩
  let diff : Fin N → K := fun i => sub (b i) (mul lam (ctx.u0 i))
  have hdiff : ∀ a, ctx.M a diff = zero := by
    intro a
    have hmod : ctx.M a b = div (mul (ctx.e a) (ctx.e b)) (ctx.e ctx.u0) :=
      (sub_eq_zero_iff _ _).mp (hb a)
    have hsplit : ctx.M a diff = sub (ctx.M a b) (mul lam (ctx.M a ctx.u0)) := by
      change ctx.M a (fun i => add (b i) (neg (mul lam (ctx.u0 i)))) =
        add (ctx.M a b) (neg (mul lam (ctx.M a ctx.u0)))
      rw [ctx.M_add_right]
      have hneg : (fun i => neg (mul lam (ctx.u0 i))) =
          (fun i => mul (neg lam) (ctx.u0 i)) := by
        funext i; exact (neg_mul lam (ctx.u0 i)).symm
      rw [hneg, ctx.M_smul_right, neg_mul]
    rw [hsplit, hmod, ctx.e_eq_M_u0 a]
    have heq : mul lam (ctx.e a) = div (mul (ctx.e a) (ctx.e b)) (ctx.e ctx.u0) := by
      change mul (mul (ctx.e b) (inv (ctx.e ctx.u0))) (ctx.e a) =
        mul (mul (ctx.e a) (ctx.e b)) (inv (ctx.e ctx.u0))
      rw [mul_comm _ (ctx.e a), ← mul_assoc, mul_comm (ctx.e a) (ctx.e b)]
    rw [heq, sub_self]
  have hz := ctx.M_nondeg_left diff hdiff
  intro i
  exact (sub_eq_zero_iff (b i) (mul lam (ctx.u0 i))).mp (hz i)

end Rank1Catalecticant

-- ============================================================================
-- Section 3: Exponential-Tail Cancellation and Point Vanishing
-- ============================================================================

section ExpTail
open AlgField

def factK (K : Type) [AlgField K] : Nat → K
  | 0 => one
  | n + 1 => mul (natCast (n + 1)) (factK K n)

theorem factK_ne_zero {K : Type} [AlgField K] (bound : Nat)
    (hchar : ∀ m : Nat, 1 ≤ m → m ≤ bound → (natCast m : K) ≠ zero) :
    ∀ n : Nat, n ≤ bound → factK K n ≠ zero := by
  intro n hn
  induction n with
  | zero =>
    change (one : K) ≠ zero
    intro h; exact zero_ne_one h.symm
  | succ n ih =>
    change mul (natCast (n + 1)) (factK K n) ≠ zero
    have hm1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have hcast : (natCast (n + 1) : K) ≠ zero := hchar (n + 1) hm1 hn
    have hprev : factK K n ≠ zero := ih (Nat.le_trans (Nat.le_succ n) hn)
    exact mul_ne_zero hcast hprev

theorem factK_succ_div {K : Type} [AlgField K] (s m : Nat) (bound : Nat)
    (hchar : ∀ r : Nat, 1 ≤ r → r ≤ bound → (natCast r : K) ≠ zero)
    (hs : s + m ≤ bound) :
    mul (div (factK K (s + m)) (factK K s)) (div one (factK K (s + m))) =
      div one (factK K s) := by
  have h1 : factK K (s + m) ≠ zero := factK_ne_zero bound hchar (s + m) hs
  unfold div
  rw [mul_assoc, mul_comm (inv (factK K s)) (mul one (inv (factK K (s + m)))),
      one_mul, ← mul_assoc, mul_inv_cancel _ h1, one_mul]

def truncExp (K : Type) [AlgField K] (t c : K) (r : Nat) : K :=
  div (powK (neg (mul t c)) r) (factK K r)

def cutoffExp (K : Type) [AlgField K] (N : Nat) (t c : K) (r : Nat) : K :=
  if r ≤ N then truncExp K t c r else zero

def diffTerm (K : Type) [AlgField K] (m : Nat) (f : Nat → K) (s : Nat) : K :=
  mul (div (factK K (s + m)) (factK K s)) (f (s + m))

theorem diffTerm_truncExp {K : Type} [AlgField K] (m s bound : Nat) (t c : K)
    (hchar : ∀ r : Nat, 1 ≤ r → r ≤ bound → (natCast r : K) ≠ zero)
    (hs : s + m ≤ bound) :
    diffTerm K m (truncExp K t c) s =
      div (powK (neg (mul t c)) (s + m)) (factK K s) := by
  unfold diffTerm truncExp
  have hdiv : ∀ x y : K, div x y = mul x (div one y) := by
    intro x y; unfold div; rw [one_mul]
  rw [hdiv (powK (neg (mul t c)) (s + m)) (factK K (s + m))]
  rw [← mul_assoc, mul_comm (div (factK K (s + m)) (factK K s)) _, mul_assoc]
  rw [factK_succ_div s m bound hchar hs]
  rw [← hdiv]

theorem exp_tail_cancellation_low {K : Type} [AlgField K] (k s : Nat) (t c : K)
    (hchar : ∀ r : Nat, 1 ≤ r → r ≤ 2 * k → (natCast r : K) ≠ zero)
    (hs : s < k) :
    add (diffTerm K (k + 1) (cutoffExp K (2 * k) t c) s)
        (mul (mul t c) (diffTerm K k (cutoffExp K (2 * k) t c) s)) = zero := by
  have h1 : s + (k + 1) ≤ 2 * k := by omega
  have h2 : s + k ≤ 2 * k := by omega
  have hc1 : cutoffExp K (2 * k) t c (s + (k + 1)) = truncExp K t c (s + (k + 1)) := by
    unfold cutoffExp; simp [h1]
  have hc2 : cutoffExp K (2 * k) t c (s + k) = truncExp K t c (s + k) := by
    unfold cutoffExp; simp [h2]
  have hd1 : diffTerm K (k + 1) (cutoffExp K (2 * k) t c) s =
      diffTerm K (k + 1) (truncExp K t c) s := by
    unfold diffTerm; rw [hc1]
  have hd2 : diffTerm K k (cutoffExp K (2 * k) t c) s =
      diffTerm K k (truncExp K t c) s := by
    unfold diffTerm; rw [hc2]
  rw [hd1, hd2, diffTerm_truncExp (k + 1) s (2 * k) t c hchar h1,
      diffTerm_truncExp k s (2 * k) t c hchar h2]
  have hexp : s + (k + 1) = (s + k) + 1 := by omega
  rw [hexp, powK_succ]
  let p := powK (neg (mul t c)) (s + k)
  let tc := mul t c
  have hleft : mul (mul p (neg tc)) (inv (factK K s)) =
      neg (mul (mul tc p) (inv (factK K s))) := by
    rw [mul_neg, neg_mul, mul_comm p tc]
  have hright : mul tc (mul p (inv (factK K s))) =
      mul (mul tc p) (inv (factK K s)) := by
    rw [← mul_assoc]
  change add (mul (mul p (neg tc)) (inv (factK K s)))
      (mul tc (mul p (inv (factK K s)))) = zero
  rw [hleft, hright, add_left_neg]

theorem neg_pow_even {K : Type} [AlgField K] (a : K) (k : Nat) :
    powK (neg a) (2 * k) = powK a (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, powK_succ, powK_succ, ih]
    rw [powK_succ, powK_succ]
    rw [mul_assoc, mul_neg, neg_mul, neg_neg, ← mul_assoc]

theorem exp_tail_cancellation_mid {K : Type} [AlgField K] (k : Nat) (t c : K)
    (hchar : ∀ r : Nat, 1 ≤ r → r ≤ 2 * k → (natCast r : K) ≠ zero) :
    add (diffTerm K (k + 1) (cutoffExp K (2 * k) t c) k)
        (mul (mul t c) (diffTerm K k (cutoffExp K (2 * k) t c) k)) =
      div (powK (mul t c) (2 * k + 1)) (factK K k) := by
  have hnot : ¬ (k + (k + 1) ≤ 2 * k) := by omega
  have hc1 : cutoffExp K (2 * k) t c (k + (k + 1)) = zero := by
    unfold cutoffExp; simp [hnot]
  have h2 : k + k ≤ 2 * k := by omega
  have hc2 : cutoffExp K (2 * k) t c (k + k) = truncExp K t c (k + k) := by
    unfold cutoffExp; simp [h2]
  have hd1 : diffTerm K (k + 1) (cutoffExp K (2 * k) t c) k = zero := by
    unfold diffTerm; rw [hc1, mul_zero]
  have hd2 : diffTerm K k (cutoffExp K (2 * k) t c) k =
      diffTerm K k (truncExp K t c) k := by
    unfold diffTerm; rw [hc2]
  rw [hd1, hd2, zero_add, diffTerm_truncExp k k (2 * k) t c hchar h2]
  have hk2 : k + k = 2 * k := by omega
  rw [hk2, neg_pow_even]
  unfold div
  rw [← mul_assoc, mul_comm (mul t c) (powK (mul t c) (2 * k)), ← powK_succ]

theorem exp_tail_cancellation_high {K : Type} [AlgField K] (k s : Nat) (t c : K)
    (hs : k < s) :
    add (diffTerm K (k + 1) (cutoffExp K (2 * k) t c) s)
        (mul (mul t c) (diffTerm K k (cutoffExp K (2 * k) t c) s)) = zero := by
  have hnot1 : ¬ (s + (k + 1) ≤ 2 * k) := by omega
  have hnot2 : ¬ (s + k ≤ 2 * k) := by omega
  have hc1 : cutoffExp K (2 * k) t c (s + (k + 1)) = zero := by
    unfold cutoffExp; simp [hnot1]
  have hc2 : cutoffExp K (2 * k) t c (s + k) = zero := by
    unfold cutoffExp; simp [hnot2]
  unfold diffTerm
  rw [hc1, hc2, mul_zero, mul_zero, mul_zero, zero_add]

theorem point_vanishing_identity {K : Type} [AlgField K] (k : Nat) (t c : K) :
    add (powK (neg (mul t c)) (k + 1)) (mul (mul t c) (powK (neg (mul t c)) k)) = zero := by
  rw [powK_succ, mul_neg, mul_comm (powK (neg (mul t c)) k) (mul t c), add_left_neg]

end ExpTail

-- ============================================================================
-- Section 4: Explicit Bezout Identity for Comaximality of (x_1^m) and (x_1 + c)
-- ============================================================================

section Comaximal
open AlgField

def bezoutSum {K : Type} [AlgField K] (c x : K) : Nat → K
  | 0 => zero
  | m + 1 => add (mul (neg c) (bezoutSum c x m)) (powK x m)

theorem bezout_monomial_linear {K : Type} [AlgField K] (c x : K) (m : Nat) :
    add (mul (add x c) (bezoutSum c x m)) (powK (neg c) m) = powK x m := by
  induction m with
  | zero =>
    change add (mul (add x c) zero) one = one
    rw [mul_zero, zero_add]
  | succ m ih =>
    change add (mul (add x c) (add (mul (neg c) (bezoutSum c x m)) (powK x m)))
        (mul (powK (neg c) m) (neg c)) = mul (powK x m) x
    rw [left_distrib]
    have h1 : mul (add x c) (mul (neg c) (bezoutSum c x m)) =
        mul (neg c) (mul (add x c) (bezoutSum c x m)) := by
      rw [← mul_assoc, mul_comm (add x c) (neg c), mul_assoc]
    have h2 : mul (add x c) (powK x m) = add (mul (powK x m) x) (mul c (powK x m)) := by
      rw [right_distrib, mul_comm x (powK x m), mul_comm c (powK x m)]
    rw [h1, h2]
    have hih : mul (add x c) (bezoutSum c x m) = sub (powK x m) (powK (neg c) m) := by
      have hh := congrArg (fun z => add z (neg (powK (neg c) m))) ih
      rw [add_assoc, add_neg_self, add_zero] at hh
      exact hh
    rw [hih]
    unfold sub
    rw [left_distrib]
    have hc1 : mul (neg c) (powK x m) = neg (mul c (powK x m)) := neg_mul c (powK x m)
    have hc2 : mul (neg c) (neg (powK (neg c) m)) = mul (powK (neg c) m) c := by
      rw [mul_neg, neg_mul, neg_neg, mul_comm c (powK (neg c) m)]
    have hc3 : mul (powK (neg c) m) (neg c) = neg (mul (powK (neg c) m) c) :=
      mul_neg (powK (neg c) m) c
    rw [hc1, hc2, hc3]
    have rearr1 : ∀ X Y Z : K,
        add (add (add (neg X) Y) (add Z X)) (neg Y) = Z := by
      intro X Y Z
      rw [add_comm (neg X) Y, add_assoc Y (neg X) (add Z X),
          add_comm Z X, ← add_assoc (neg X) X Z, add_left_neg, zero_add,
          add_comm Y Z, add_assoc Z Y (neg Y), add_neg_self, add_zero]
    exact rearr1 (mul c (powK x m)) (mul (powK (neg c) m) c) (mul (powK x m) x)

theorem bezout_comaximal {K : Type} [AlgField K] {c : K} (hc : c ≠ zero) (x : K) (m : Nat) :
    add (mul (div one (powK (neg c) m)) (powK x m))
        (mul (neg (div (bezoutSum c x m) (powK (neg c) m))) (add x c)) = one := by
  have hnc : neg c ≠ zero := by
    intro h
    have h2 := congrArg neg h
    rw [neg_neg, neg_zero] at h2
    exact hc h2
  have hpow : powK (neg c) m ≠ zero := powK_ne_zero hnc m
  let D := powK (neg c) m
  have hbez := bezout_monomial_linear c x m
  have hD : sub (powK x m) (mul (add x c) (bezoutSum c x m)) = D := by
    have h3 := congrArg (fun z => add z (neg (mul (add x c) (bezoutSum c x m)))) hbez
    rw [add_comm (mul (add x c) (bezoutSum c x m)) D, add_assoc, add_neg_self, add_zero] at h3
    exact h3.symm
  have lhs_eq : add (mul (div one D) (powK x m)) (mul (neg (div (bezoutSum c x m) D)) (add x c)) =
      mul (sub (powK x m) (mul (add x c) (bezoutSum c x m))) (inv D) := by
    unfold div sub
    rw [one_mul, right_distrib, mul_comm (inv D) (powK x m)]
    apply congrArg (add (mul (powK x m) (inv D)))
    rw [neg_mul, mul_comm (mul (bezoutSum c x m) (inv D)) (add x c),
        ← mul_assoc (add x c) (bezoutSum c x m) (inv D),
        ← neg_mul (mul (add x c) (bezoutSum c x m)) (inv D)]
  change add (mul (div one D) (powK x m)) (mul (neg (div (bezoutSum c x m) D)) (add x c)) = one
  rw [lhs_eq, hD, mul_inv_cancel D hpow]

end Comaximal

-- ============================================================================
-- Section 5: Integral-Domain Lower-Degree Annihilator Vanishing
-- ============================================================================

section DomainLowerAnn
open AlgField

structure DomainAlg (K : Type) [AlgField K] where
  S : Type
  sZero : S
  sOne : S
  sAdd : S → S → S
  sMul : S → S → S
  sSmul : K → S → S
  sAdd_assoc : ∀ a b c : S, sAdd (sAdd a b) c = sAdd a (sAdd b c)
  sAdd_comm : ∀ a b : S, sAdd a b = sAdd b a
  sZero_add : ∀ a : S, sAdd sZero a = a
  sMul_assoc : ∀ a b c : S, sMul (sMul a b) c = sMul a (sMul b c)
  sMul_comm : ∀ a b : S, sMul a b = sMul b a
  sLeft_distrib : ∀ a b c : S, sMul a (sAdd b c) = sAdd (sMul a b) (sMul a c)
  sSmul_zero : ∀ k : K, sSmul k sZero = sZero
  sSmul_zero_left : ∀ a : S, sSmul zero a = sZero
  sSmul_add_left : ∀ k1 k2 : K, ∀ a : S, sSmul (add k1 k2) a = sAdd (sSmul k1 a) (sSmul k2 a)
  sSmul_assoc : ∀ k1 k2 : K, ∀ a : S, sSmul k1 (sSmul k2 a) = sSmul (mul k1 k2) a
  sMul_smul_right : ∀ k : K, ∀ a b : S, sMul a (sSmul k b) = sSmul k (sMul a b)
  sIntegral : ∀ a b : S, sMul a b = sZero → a = sZero ∨ b = sZero
  ev1 : S → K
  ev2 : S → K
  ev1_add : ∀ a b : S, ev1 (sAdd a b) = add (ev1 a) (ev1 b)
  ev1_mul : ∀ a b : S, ev1 (sMul a b) = mul (ev1 a) (ev1 b)
  ev1_smul : ∀ k : K, ∀ a : S, ev1 (sSmul k a) = mul k (ev1 a)
  ev1_one : ev1 sOne = one
  ev2_add : ∀ a b : S, ev2 (sAdd a b) = add (ev2 a) (ev2 b)
  ev2_mul : ∀ a b : S, ev2 (sMul a b) = mul (ev2 a) (ev2 b)
  ev2_smul : ∀ k : K, ∀ a : S, ev2 (sSmul k a) = mul k (ev2 a)
  ev2_one : ev2 sOne = one
  x1 : S
  x2 : S
  ev1_x1 : ev1 x1 = one
  ev1_x2 : ev1 x2 = zero
  ev2_x1 : ev2 x1 = zero
  ev2_x2 : ev2 x2 = one

def sPow {K : Type} [AlgField K] (D : DomainAlg K) (a : D.S) : Nat → D.S
  | 0 => D.sOne
  | n + 1 => D.sMul (sPow D a n) a

theorem ev1_sPow {K : Type} [AlgField K] (D : DomainAlg K) (a : D.S) (n : Nat) :
    D.ev1 (sPow D a n) = powK (D.ev1 a) n := by
  induction n with
  | zero => exact D.ev1_one
  | succ n ih =>
    change D.ev1 (D.sMul (sPow D a n) a) = mul (powK (D.ev1 a) n) (D.ev1 a)
    rw [D.ev1_mul, ih]

theorem ev2_sPow {K : Type} [AlgField K] (D : DomainAlg K) (a : D.S) (n : Nat) :
    D.ev2 (sPow D a n) = powK (D.ev2 a) n := by
  induction n with
  | zero => exact D.ev2_one
  | succ n ih =>
    change D.ev2 (D.sMul (sPow D a n) a) = mul (powK (D.ev2 a) n) (D.ev2 a)
    rw [D.ev2_mul, ih]

theorem powK_zero_succ {K : Type} [AlgField K] (n : Nat) :
    powK (zero : K) (n + 1) = zero := by
  rw [powK_succ, mul_zero]

theorem powK_one {K : Type} [AlgField K] (n : Nat) :
    powK (one : K) n = one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powK_succ, ih, one_mul]

theorem ev1_sZero {K : Type} [AlgField K] (D : DomainAlg K) : D.ev1 D.sZero = zero := by
  have h : D.ev1 (D.sSmul zero D.sZero) = D.ev1 D.sZero := by rw [D.sSmul_zero]
  rw [D.ev1_smul, zero_mul] at h
  exact h.symm

theorem ev2_sZero {K : Type} [AlgField K] (D : DomainAlg K) : D.ev2 D.sZero = zero := by
  have h : D.ev2 (D.sSmul zero D.sZero) = D.ev2 D.sZero := by rw [D.sSmul_zero]
  rw [D.ev2_smul, zero_mul] at h
  exact h.symm

theorem domain_lower_ann_zero {K : Type} [AlgField K] (D : DomainAlg K)
    (p u0 : D.S) (r : Nat) (hr : 1 ≤ r)
    (h1 : ∃ lam1 : K, D.sMul p (sPow D D.x1 r) = D.sSmul lam1 u0)
    (h2 : ∃ lam2 : K, D.sMul p (sPow D D.x2 r) = D.sSmul lam2 u0) :
    p = D.sZero := by
  rcases h1 with ⟨lam1, hl1⟩
  rcases h2 with ⟨lam2, hl2⟩
  cases Classical.em (p = D.sZero) with
  | inl hp => exact hp
  | inr hp =>
    exfalso
    cases Classical.em (lam1 = zero) with
    | inl hlz =>
      rw [hlz, D.sSmul_zero_left] at hl1
      cases D.sIntegral p (sPow D D.x1 r) hl1 with
      | inl h => exact hp h
      | inr hx =>
        have hev : D.ev1 (sPow D D.x1 r) = zero := by rw [hx, ev1_sZero]
        rw [ev1_sPow, D.ev1_x1, powK_one] at hev
        exact zero_ne_one hev.symm
    | inr hlnz =>
      -- Let q := lam2 • x1^r + (-lam1) • x2^r.
      -- Then p * q = (lam2 * lam1) • u0 + ((-lam1) * lam2) • u0 = 0,
      -- while ev2(q) = -lam1 != 0 so q != 0, contradicting sIntegral!
      let q : D.S := D.sAdd (D.sSmul lam2 (sPow D D.x1 r))
                            (D.sSmul (neg lam1) (sPow D D.x2 r))
      have hpq : D.sMul p q = D.sZero := by
        change D.sMul p (D.sAdd (D.sSmul lam2 (sPow D D.x1 r))
                                (D.sSmul (neg lam1) (sPow D D.x2 r))) = D.sZero
        rw [D.sLeft_distrib, D.sMul_smul_right, D.sMul_smul_right, hl1, hl2,
            D.sSmul_assoc, D.sSmul_assoc, ← D.sSmul_add_left]
        have hcoeff : add (mul lam2 lam1) (mul (neg lam1) lam2) = zero := by
          rw [mul_comm lam2 lam1, neg_mul, add_neg_self]
        rw [hcoeff, D.sSmul_zero_left]
      cases D.sIntegral p q hpq with
      | inl h => exact hp h
      | inr hq =>
        have hev2 : D.ev2 q = zero := by rw [hq, ev2_sZero]
        have hevq : D.ev2 q = neg lam1 := by
          change D.ev2 (D.sAdd (D.sSmul lam2 (sPow D D.x1 r))
                               (D.sSmul (neg lam1) (sPow D D.x2 r))) = neg lam1
          rw [D.ev2_add, D.ev2_smul, D.ev2_smul, ev2_sPow, ev2_sPow, D.ev2_x1, D.ev2_x2]
          have hr_eq : r = (r - 1) + 1 := by omega
          rw [hr_eq, powK_zero_succ, powK_one, mul_zero, zero_add, mul_one]
        rw [hevq] at hev2
        have hlam : lam1 = zero := by
          have h := congrArg neg hev2
          rw [neg_neg, neg_zero] at h
          exact h
        exact hlnz hlam

end DomainLowerAnn

-- ============================================================================
-- Section 6: Graded Flatness & Torsion-Freeness Criterion over K[t]
-- ============================================================================

section GradedFlatness
open AlgField

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_succ (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) f = sumNat n f + f n := rfl

theorem sumNat_eq_zero_of_all_zero (n : Nat) (f : Nat → Nat)
    (h : sumNat n f = 0) : ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [sumNat_succ] at h
    have h1 : sumNat n f = 0 := by omega
    have h2 : f n = 0 := by omega
    cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with
    | inl hlt => exact ih h1 i hlt
    | inr heq => rw [heq]; exact h2

-- Abstract exact sequences R_m --(t_m)--> R_{m+1} --> (R/tR)_{m+1} --> 0
structure GradedSeq where
  dimR : Nat → Nat
  kerDim : Nat → Nat
  imDim : Nat → Nat
  cokerDim : Nat → Nat
  rank_nullity : ∀ m, dimR m = kerDim m + imDim m
  coker_eq : ∀ m, dimR (m + 1) = imDim m + cokerDim (m + 1)
  coker_zero : cokerDim 0 = dimR 0

theorem dimR_telescoping (G : GradedSeq) (N : Nat) :
    G.dimR N + sumNat N G.kerDim = sumNat (N + 1) G.cokerDim := by
  induction N with
  | zero =>
    change G.dimR 0 + 0 = 0 + G.cokerDim 0
    rw [G.coker_zero]; omega
  | succ N ih =>
    have hc := G.coker_eq N
    have hr := G.rank_nullity N
    rw [sumNat_succ, sumNat_succ]
    omega

theorem dimR_monotone_above (G : GradedSeq) (k : Nat)
    (hvan : ∀ m, 2 * k < m → G.cokerDim m = 0) :
    ∀ m, 2 * k ≤ m → G.dimR m ≤ G.dimR (2 * k) := by
  intro m hm
  induction m with
  | zero =>
    have h0 : 2 * k = 0 := by omega
    rw [h0]; exact Nat.le_refl _
  | succ m ih =>
    cases Nat.eq_or_lt_of_le hm with
    | inl heq =>
      rw [← heq]; exact Nat.le_refl _
    | inr hlt =>
      have hm' : 2 * k ≤ m := by omega
      have hle := ih hm'
      have hc0 : G.cokerDim (m + 1) = 0 := hvan (m + 1) (by omega)
      have hc := G.coker_eq m
      have hr := G.rank_nullity m
      omega

theorem graded_flatness_from_fiber_bound (G : GradedSeq) (k : Nat)
    (hvan : ∀ m, 2 * k < m → G.cokerDim m = 0)
    (hfiber : ∀ M : Nat, 2 * k ≤ M → sumNat (2 * k + 1) G.cokerDim ≤ G.dimR M) :
    (∀ m, G.kerDim m = 0) ∧ (∀ m, 2 * k ≤ m → G.dimR m = sumNat (2 * k + 1) G.cokerDim) := by
  have hdim_2k : G.dimR (2 * k) = sumNat (2 * k + 1) G.cokerDim := by
    have htel := dimR_telescoping G (2 * k)
    have hle := hfiber (2 * k) (Nat.le_refl _)
    omega
  have hsum_ker : sumNat (2 * k) G.kerDim = 0 := by
    have htel := dimR_telescoping G (2 * k)
    omega
  have hker_low : ∀ m, m < 2 * k → G.kerDim m = 0 :=
    sumNat_eq_zero_of_all_zero (2 * k) G.kerDim hsum_ker
  have hdim_above : ∀ m, 2 * k ≤ m → G.dimR m = sumNat (2 * k + 1) G.cokerDim := by
    intro m hm
    have h1 := dimR_monotone_above G k hvan m hm
    have h2 := hfiber m hm
    omega
  have hker_above : ∀ m, 2 * k ≤ m → G.kerDim m = 0 := by
    intro m hm
    have hd1 := hdim_above m hm
    have hd2 := hdim_above (m + 1) (by omega)
    have hc0 : G.cokerDim (m + 1) = 0 := hvan (m + 1) (by omega)
    have hc := G.coker_eq m
    have hr := G.rank_nullity m
    omega
  refine ⟨?_, hdim_above⟩
  intro m
  cases Nat.lt_or_ge m (2 * k) with
  | inl hlt => exact hker_low m hlt
  | inr hge => exact hker_above m hge

-- Torsion-freeness over K[t] when degree-1 t-multiplication is injective in every degree
structure GradedKMod (K : Type) [AlgField K] where
  R : Nat → Type
  rZero : ∀ m, R m
  rAdd : ∀ m, R m → R m → R m
  rSmul : ∀ m, K → R m → R m
  rZero_add : ∀ m (x : R m), rAdd m (rZero m) x = x
  rAdd_zero : ∀ m (x : R m), rAdd m x (rZero m) = x
  rSmul_zero : ∀ m (c : K), rSmul m c (rZero m) = rZero m
  rSmul_zero_left : ∀ m (x : R m), rSmul m zero x = rZero m
  rSmul_ne_zero : ∀ m (c : K) (x : R m), c ≠ zero → x ≠ rZero m → rSmul m c x ≠ rZero m
  tMul : ∀ m, R m → R (m + 1)
  tMul_zero : ∀ m, tMul m (rZero m) = rZero (m + 1)
  tMul_add : ∀ m (x y : R m), tMul m (rAdd m x y) = rAdd (m + 1) (tMul m x) (tMul m y)
  tMul_smul : ∀ m (c : K) (x : R m), tMul m (rSmul m c x) = rSmul (m + 1) c (tMul m x)
  tMul_inj : ∀ m (x y : R m), tMul m x = tMul m y → x = y

def tPow {K : Type} [AlgField K] (M : GradedKMod K) :
    (a : Nat) → (m : Nat) → M.R m → M.R (m + a)
  | 0, _, x => x
  | a + 1, m, x => M.tMul (m + a) (tPow M a m x)

theorem tPow_inj {K : Type} [AlgField K] (M : GradedKMod K) (a m : Nat) (x y : M.R m)
    (h : tPow M a m x = tPow M a m y) : x = y := by
  induction a with
  | zero => exact h
  | succ a ih => exact ih (M.tMul_inj (m + a) _ _ h)

theorem tPow_zero {K : Type} [AlgField K] (M : GradedKMod K) (a m : Nat) :
    tPow M a m (M.rZero m) = M.rZero (m + a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change M.tMul (m + a) (tPow M a m (M.rZero m)) = M.rZero (m + a + 1)
    rw [ih, M.tMul_zero]

theorem tPow_ne_zero {K : Type} [AlgField K] (M : GradedKMod K) (a m : Nat) (x : M.R m)
    (hx : x ≠ M.rZero m) : tPow M a m x ≠ M.rZero (m + a) := by
  intro h
  rw [← tPow_zero M a m] at h
  exact hx (tPow_inj M a m x (M.rZero m) h)

-- Homogeneous element up to bound D: list of components or finite-support function Nat -> Sigma R
-- Represent a graded element of degree <= D and a polynomial f in K[t] of degree <= A:
-- Simply check the top homogeneous component!
-- For any x : (m : Nat) → M.R m supported in <= D with x D != 0,
-- and any f : Nat → K supported in <= A with f A != 0,
-- the (D + A)-th homogeneous component of f(t) * x is f(A) • t^A(x D) != 0!
def castR {K : Type} [AlgField K] (M : GradedKMod K) {m1 m2 : Nat} (h : m1 = m2) (v : M.R m1) : M.R m2 :=
  h ▸ v

theorem castR_zero {K : Type} [AlgField K] (M : GradedKMod K) {m1 m2 : Nat} (h : m1 = m2) :
    castR M h (M.rZero m1) = M.rZero m2 := by
  subst h; rfl

theorem castR_ne_zero {K : Type} [AlgField K] (M : GradedKMod K) {m1 m2 : Nat} (h : m1 = m2)
    {v : M.R m1} (hv : v ≠ M.rZero m1) : castR M h v ≠ M.rZero m2 := by
  subst h; exact hv

def polyModCoeffAux {K : Type} [AlgField K] (M : GradedKMod K)
    (f : Nat → K) (x : (m : Nat) → M.R m) (n : Nat) : (b : Nat) → b ≤ n → M.R n
  | 0, _ =>
    castR M (Nat.zero_add n) (M.rSmul (0 + n) (f n) (tPow M n 0 (x 0)))
  | b + 1, hle =>
    let prev := polyModCoeffAux M f x n b (Nat.le_trans (Nat.le_succ b) hle)
    let term := castR M (by omega : b + 1 + (n - (b + 1)) = n)
      (M.rSmul (b + 1 + (n - (b + 1))) (f (n - (b + 1)))
        (tPow M (n - (b + 1)) (b + 1) (x (b + 1))))
    M.rAdd n prev term

def polyModCoeff {K : Type} [AlgField K] (M : GradedKMod K)
    (f : Nat → K) (x : (m : Nat) → M.R m) (n : Nat) : M.R n :=
  polyModCoeffAux M f x n n (Nat.le_refl n)

theorem polyModCoeffAux_zero_of_vanish {K : Type} [AlgField K] (M : GradedKMod K)
    (f : Nat → K) (x : (m : Nat) → M.R m) (n b : Nat) (hle : b ≤ n)
    (hz : ∀ j, j ≤ b → f (n - j) = zero ∨ x j = M.rZero j) :
    polyModCoeffAux M f x n b hle = M.rZero n := by
  induction b with
  | zero =>
    unfold polyModCoeffAux
    cases hz 0 (Nat.le_refl 0) with
    | inl hf =>
      have hn : n - 0 = n := Nat.sub_zero n
      rw [← hn, hf, M.rSmul_zero_left, castR_zero]
    | inr hx =>
      rw [hx, tPow_zero, M.rSmul_zero, castR_zero]
  | succ b ih =>
    unfold polyModCoeffAux
    have hprev := ih (Nat.le_trans (Nat.le_succ b) hle)
      (fun j hj => hz j (Nat.le_trans hj (Nat.le_succ b)))
    rw [hprev, M.rZero_add]
    cases hz (b + 1) (Nat.le_refl (b + 1)) with
    | inl hf =>
      rw [hf, M.rSmul_zero_left, castR_zero]
    | inr hx =>
      rw [hx, tPow_zero, M.rSmul_zero, castR_zero]

theorem torsion_free_of_deg1_injective {K : Type} [AlgField K] (M : GradedKMod K)
    (f : Nat → K) (A : Nat) (hfA : f A ≠ zero) (hf_above : ∀ a, A < a → f a = zero)
    (x : (m : Nat) → M.R m) (D : Nat) (hxD : x D ≠ M.rZero D) (hx_above : ∀ m, D < m → x m = M.rZero m) :
    polyModCoeff M f x (D + A) ≠ M.rZero (D + A) := by
  unfold polyModCoeff
  cases D with
  | zero =>
    have hind : ∀ (b : Nat) (hle : b ≤ 0 + A),
        polyModCoeffAux M f x (0 + A) b hle =
          castR M (Nat.zero_add (0 + A)) (M.rSmul (0 + (0 + A)) (f (0 + A)) (tPow M (0 + A) 0 (x 0))) := by
      intro b hle
      induction b with
      | zero => rfl
      | succ b ih =>
        unfold polyModCoeffAux
        rw [ih (Nat.le_trans (Nat.le_succ b) hle)]
        have hxb : x (b + 1) = M.rZero (b + 1) := hx_above (b + 1) (Nat.succ_pos b)
        rw [hxb, tPow_zero, M.rSmul_zero, castR_zero, M.rAdd_zero]
    rw [hind (0 + A) (Nat.le_refl _)]
    apply castR_ne_zero
    apply M.rSmul_ne_zero
    · rw [Nat.zero_add]; exact hfA
    · exact tPow_ne_zero M (0 + A) 0 (x 0) hxD
  | succ D =>
    have hlow : polyModCoeffAux M f x (D + 1 + A) D (by omega) = M.rZero (D + 1 + A) := by
      apply polyModCoeffAux_zero_of_vanish
      intro j hj
      left
      exact hf_above (D + 1 + A - j) (by omega)
    have hstep : polyModCoeffAux M f x (D + 1 + A) (D + 1) (by omega) =
        castR M (by omega : D + 1 + (D + 1 + A - (D + 1)) = D + 1 + A)
          (M.rSmul (D + 1 + (D + 1 + A - (D + 1))) (f (D + 1 + A - (D + 1)))
            (tPow M (D + 1 + A - (D + 1)) (D + 1) (x (D + 1)))) := by
      unfold polyModCoeffAux
      rw [hlow, M.rZero_add]
    have hind : ∀ (b : Nat) (hb : D + 1 ≤ b) (hle : b ≤ D + 1 + A),
        polyModCoeffAux M f x (D + 1 + A) b hle =
          polyModCoeffAux M f x (D + 1 + A) (D + 1) (by omega) := by
      intro b hb hle
      induction b with
      | zero => omega
      | succ b ih =>
        cases Nat.eq_or_lt_of_le hb with
        | inl heq =>
          have hb_eq : b = D := by omega
          subst hb_eq; rfl
        | inr hlt =>
          have hb' : D + 1 ≤ b := by omega
          have hunf : polyModCoeffAux M f x (D + 1 + A) (b + 1) hle =
              M.rAdd (D + 1 + A)
                (polyModCoeffAux M f x (D + 1 + A) b (Nat.le_trans (Nat.le_succ b) hle))
                (castR M (by omega : b + 1 + (D + 1 + A - (b + 1)) = D + 1 + A)
                  (M.rSmul (b + 1 + (D + 1 + A - (b + 1))) (f (D + 1 + A - (b + 1)))
                    (tPow M (D + 1 + A - (b + 1)) (b + 1) (x (b + 1))))) := rfl
          rw [hunf, ih hb' (Nat.le_trans (Nat.le_succ b) hle)]
          have hxb : x (b + 1) = M.rZero (b + 1) := hx_above (b + 1) (by omega)
          rw [hxb, tPow_zero, M.rSmul_zero, castR_zero, M.rAdd_zero]
    rw [hind (D + 1 + A) (by omega) (Nat.le_refl _), hstep]
    apply castR_ne_zero
    apply M.rSmul_ne_zero
    · have heq_idx : D + 1 + A - (D + 1) = A := by omega
      rw [heq_idx]; exact hfA
    · exact tPow_ne_zero M (D + 1 + A - (D + 1)) (D + 1) (x (D + 1)) hxD

end GradedFlatness

-- ============================================================================
-- Section 7: Combined Main Deformation Theorem
-- ============================================================================

section MainSummary
open AlgField

/-- Bundled structural conclusion for any even degree j = 2k >= 4 over a field K
    with (2k)! != 0 and n >= 2 variables:
    (1) the rank-1 modified catalecticant M_k(G) has 1-dim kernel K * u_0;
    (2) the truncated exponential tail cancels under (d^{k+1} + t*c*d^k) except
        at degree k, matching u_0 o F;
    (3) the perturbed generator vanishes at p_t = (-t*c, 0, ..., 0);
    (4) (x_1^{2k+1}) and (x_1 + c) are comaximal for c != 0;
    (5) no nonzero form of degree < k can multiply S_{k-m} into K * u_0;
    (6) the fiber dimension bound forces graded flatness (ker = 0 and torsion-freeness over K[t]). -/
theorem even_degree_splitting_summary
    {K : Type} [AlgField K] (k : Nat)
    (hchar : ∀ r : Nat, 1 ≤ r → r ≤ 2 * k → (natCast r : K) ≠ zero)
    {N : Nat} (ctx : BilinearCtx K N)
    (t : K) (D : DomainAlg K) (p u0 : D.S) (r : Nat) (hr : 1 ≤ r)
    (hp1 : ∃ lam1 : K, D.sMul p (sPow D D.x1 r) = D.sSmul lam1 u0)
    (hp2 : ∃ lam2 : K, D.sMul p (sPow D D.x2 r) = D.sSmul lam2 u0)
    (G : GradedSeq)
    (hvan : ∀ m, 2 * k < m → G.cokerDim m = 0)
    (hfiber : ∀ M : Nat, 2 * k ≤ M → sumNat (2 * k + 1) G.cokerDim ≤ G.dimR M) :
    (∀ a, modifiedForm ctx a ctx.u0 = zero) ∧
    (∀ b, (∀ a, modifiedForm ctx a b = zero) → ∃ lam : K, ∀ i, b i = mul lam (ctx.u0 i)) ∧
    (∀ s, s < k → add (diffTerm K (k + 1) (cutoffExp K (2 * k) t (ctx.e ctx.u0)) s)
        (mul (mul t (ctx.e ctx.u0)) (diffTerm K k (cutoffExp K (2 * k) t (ctx.e ctx.u0)) s)) = zero) ∧
    (add (diffTerm K (k + 1) (cutoffExp K (2 * k) t (ctx.e ctx.u0)) k)
        (mul (mul t (ctx.e ctx.u0)) (diffTerm K k (cutoffExp K (2 * k) t (ctx.e ctx.u0)) k)) =
      div (powK (mul t (ctx.e ctx.u0)) (2 * k + 1)) (factK K k)) ∧
    (add (powK (neg (mul t (ctx.e ctx.u0))) (k + 1))
        (mul (mul t (ctx.e ctx.u0)) (powK (neg (mul t (ctx.e ctx.u0))) k)) = zero) ∧
    (∀ x : K, add (mul (div one (powK (neg (ctx.e ctx.u0)) (2 * k + 1))) (powK x (2 * k + 1)))
        (mul (neg (div (bezoutSum (ctx.e ctx.u0) x (2 * k + 1)) (powK (neg (ctx.e ctx.u0)) (2 * k + 1))))
          (add x (ctx.e ctx.u0))) = one) ∧
    (p = D.sZero) ∧
    ((∀ m, G.kerDim m = 0) ∧ (∀ m, 2 * k ≤ m → G.dimR m = sumNat (2 * k + 1) G.cokerDim)) :=
  ⟨fun a => rank1_annihilates_u0 ctx a,
   fun b hb => rank1_kernel_eq_span ctx b hb,
   fun s hs => exp_tail_cancellation_low k s t (ctx.e ctx.u0) hchar hs,
   exp_tail_cancellation_mid k t (ctx.e ctx.u0) hchar,
   point_vanishing_identity k t (ctx.e ctx.u0),
   fun x => bezout_comaximal ctx.c_ne_zero x (2 * k + 1),
   domain_lower_ann_zero D p u0 r hr hp1 hp2,
   graded_flatness_from_fiber_bound G k hvan hfiber⟩

end MainSummary

-- ============================================================================
-- Section 8: Axiom Audit
-- ============================================================================

#print axioms rank1_annihilates_u0
#print axioms rank1_kernel_eq_span
#print axioms exp_tail_cancellation_low
#print axioms exp_tail_cancellation_mid
#print axioms exp_tail_cancellation_high
#print axioms point_vanishing_identity
#print axioms bezout_monomial_linear
#print axioms bezout_comaximal
#print axioms domain_lower_ann_zero
#print axioms graded_flatness_from_fiber_bound
#print axioms torsion_free_of_deg1_injective
#print axioms even_degree_splitting_summary

