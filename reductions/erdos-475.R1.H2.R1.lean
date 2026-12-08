import OMAReductions.R_erdos_475_R1
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Nullstellensatz

/-!
At size thirteen, a single Bézout combination of the two punctured
Costa–Pellegrini coefficients suffices. The integer identity and the
range of sizes at least fourteen are separate hypotheses. The argument
uses the same polynomial as the accepted small-size reduction.
-/

namespace OMA.R_erdos_475_R1_H2_R1
open MvPolynomial
open OMA.S_erdos_475
open scoped BigOperators

private theorem eval_prefix {k p : ℕ} (s : Fin k → ZMod p) (i : Fin k) :
    eval s ((((List.ofFn (fun j : Fin (k) => (X j : MvPolynomial (Fin (k)) (ZMod p)))).take ((i).val+1)).sum)) = ((List.ofFn s).take (i.val+1)).sum := by
  rw [map_list_sum, List.map_take, List.map_ofFn]
  have h : (⇑(eval s) ∘ fun j : Fin k => (X j : MvPolynomial (Fin k) (ZMod p))) = s := by funext j; simp
  rw [h]


private theorem bridge (p m : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hc : A.card = m+1)
    (hA : ∀ a ∈ A, a ≠ 0)
    (t : Fin (m+1) →₀ ℕ) (ht : (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ZMod p))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum))))).coeff t ≠ 0)
    (hdeg : (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ZMod p))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum))))).totalDegree = t.degree) (htk : ∀ i, t i < m+1) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  classical
  obtain ⟨s, hs, hval⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ZMod p))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum))))) t ht hdeg (fun _ => A) (by simpa [hc] using htk)
  have hdiff (i j : Fin (m+1)) (hij : i<j) : s j ≠ s i := by
    intro hz
    apply hval
    rw [map_mul,map_prod]
    have h : (∏ a ∈ ((Finset.univ : Finset (Fin ((m+1)) × Fin ((m+1)))).filter (fun ij => ij.1 < ij.2)), eval s (X a.2 - X a.1)) = 0 := by
      apply Finset.prod_eq_zero (i := (i,j))
      · simp [hij]
      · simp [hz]
    rw [h,zero_mul]
  have hinterval (i j : Fin m) (hij : i<j) :
      ((List.ofFn s).take (j.val+2)).sum ≠ ((List.ofFn s).take (i.val+1)).sum := by
    intro hz
    apply hval
    rw [map_mul]
    have h : eval s (∏ a ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)), ((((List.ofFn (fun j : Fin ((m+1)) => (X j : MvPolynomial (Fin ((m+1))) (ZMod p)))).take ((a.2.succ).val+1)).sum) -
        (((List.ofFn (fun j : Fin ((m+1)) => (X j : MvPolynomial (Fin ((m+1))) (ZMod p)))).take ((a.1.castSucc).val+1)).sum))) = 0 := by
      rw [map_prod]
      apply Finset.prod_eq_zero (i := (i,j))
      · simp [hij]
      · change eval s ((((List.ofFn (fun j : Fin ((m+1)) => (X j : MvPolynomial (Fin ((m+1))) (ZMod p)))).take ((j.succ).val+1)).sum) - (((List.ofFn (fun j : Fin ((m+1)) => (X j : MvPolynomial (Fin ((m+1))) (ZMod p)))).take ((i.castSucc).val+1)).sum)) = 0
        rw [map_sub,eval_prefix,eval_prefix]
        change ((List.ofFn s).take (j.val+2)).sum -
          ((List.ofFn s).take (i.val+1)).sum = 0
        rw [hz,sub_self]
    rw [h,mul_zero]
  have hinj : Function.Injective s := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (hdiff i j hij h.symm).elim
    · exact hij
    · exact (hdiff j i hji h).elim
  let l := List.ofFn s
  have hnodup : l.Nodup := (List.nodup_ofFn).2 hinj
  have hsub : l.toFinset ⊆ A := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ha)
    exact hs i
  refine ⟨l,hnodup,Finset.eq_of_subset_of_card_le hsub ?_,?_⟩
  · rw [List.toFinset_card_of_nodup hnodup,hc]
    simp [l]
  · have hl : l.length = m+1 := by simp [l]
    have hinc : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ l.length →
        (l.take a).sum ≠ (l.take b).sum := by
      intro a b ha hab hb
      by_cases hh : b = a+1
      · subst b
        have ha' : a < m+1 := by omega
        have ham : a < l.length := by omega
        have htake := List.take_succ_eq_append_getElem (l := l) (i := a) ham
        rw [htake,List.sum_append,List.sum_singleton]
        intro he
        have hz : l[a] = 0 := by
          have hh' : (l.take a).sum + l[a] = (l.take a).sum + 0 := by simpa using he.symm
          exact add_left_cancel hh'
        have hpos : l[a] = s ⟨a,ha'⟩ := by simp only [l,List.getElem_ofFn]
        exact hA _ (hs ⟨a,ha'⟩) (hpos ▸ hz)
      · let i : Fin m := ⟨a-1,by omega⟩
        let j : Fin m := ⟨b-2,by omega⟩
        have hij : i<j := by change a-1 < b-2; omega
        have hi : i.val+1=a := by dsimp [i]; omega
        have hj : j.val+2=b := by dsimp [j]; omega
        have ho := hinterval i j hij
        rw [hi,hj] at ho
        exact ho.symm
    intro a b ha ha' hb hb' h
    rcases lt_trichotomy a b with hab | he | hba
    · exact (hinc a b ha hab hb' h).elim
    · exact he
    · exact (hinc b a hb hba ha' h.symm).elim

private theorem list_linear {k p : ℕ} [Fact p.Prime] (l : List (MvPolynomial (Fin k) (ZMod p)))
    (hl : ∀ a ∈ l, a.totalDegree ≤ 1) : l.sum.totalDegree ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons]
    exact (totalDegree_add a l.sum).trans (max_le (hl _ (by simp))
      (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))))

private theorem prefix_linear (k p : ℕ) [Fact p.Prime] (i : Fin k) :
    ((((List.ofFn (fun j : Fin (k) => (X j : MvPolynomial (Fin (k)) (ZMod p)))).take ((i).val+1)).sum)).totalDegree ≤ 1 := by
  apply list_linear
  intro a ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take ha)
  simp [totalDegree_X]


private theorem card_pairs (k : ℕ) : (((Finset.univ : Finset (Fin (k) × Fin (k))).filter (fun ij => ij.1 < ij.2))).card = k.choose 2 := by
  simpa using (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin k))))

private theorem degree_upper (m p : ℕ) [Fact p.Prime] :
    (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ZMod p))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum))))).totalDegree ≤ (m+1).choose 2 + m.choose 2 := by
  classical
  have h1 : (∏ ij ∈ ((Finset.univ : Finset (Fin ((m+1)) × Fin ((m+1)))).filter (fun ij => ij.1 < ij.2)), (X ij.2-X ij.1) : MvPolynomial (Fin (m+1)) (ZMod p)).totalDegree ≤ (m+1).choose 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _ij ∈ ((Finset.univ : Finset (Fin ((m+1)) × Fin ((m+1)))).filter (fun ij => ij.1 < ij.2)), (1:ℕ) := Finset.sum_le_sum fun ij _ =>
        (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_X]))
      _ = _ := by simp [card_pairs]
  have h2 : (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)), ((((List.ofFn (fun j : Fin ((m+1)) => (X j : MvPolynomial (Fin ((m+1))) (ZMod p)))).take ((ij.2.succ).val+1)).sum) -
      (((List.ofFn (fun j : Fin ((m+1)) => (X j : MvPolynomial (Fin ((m+1))) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum))).totalDegree ≤ m.choose 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)), (1:ℕ) := Finset.sum_le_sum fun ij _ =>
        (totalDegree_sub _ _).trans (max_le (prefix_linear _ _ _) (prefix_linear _ _ _))
      _ = _ := by simp [card_pairs]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)

private theorem bridge_of_coefficient (p m : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hc : A.card = m+1)
    (hA : ∀ a ∈ A, a ≠ 0)
    (t : Fin (m+1) →₀ ℕ) (ht : (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ZMod p))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum))))).coeff t ≠ 0)
    (hdt : t.degree = (m+1).choose 2 + m.choose 2) (htk : ∀ i, t i < m+1) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  apply bridge p m A hc hA t ht _ htk
  apply le_antisymm ((degree_upper m p).trans_eq hdt.symm)
  by_contra! h
  exact ht (coeff_eq_zero_of_totalDegree_lt h)

private theorem lt_e (k j : ℕ) (hk : 0 < k) (i : Fin k) : (Finsupp.onFinset Finset.univ (fun i : Fin (k) => if i.val = j then 0 else (k)-1) (by simp)) i < k := by
  simp only [Finsupp.onFinset_apply]
  split <;> omega

private theorem map_poly (m p : ℕ) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) ((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ℤ))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.1.castSucc).val+1)).sum)))) = ((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ZMod p))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum)))) := by
  rw [map_mul, map_prod, map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro ij hij
    simp
  · apply Finset.prod_congr rfl
    intro ij hij
    simp only [map_sub, map_list_sum, List.map_take, List.map_ofFn]
    have hf : (⇑(MvPolynomial.map (Int.castRingHom (ZMod p))) ∘
        fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) ℤ)) = (fun j => X j) := by
      funext j
      exact MvPolynomial.map_X _ _
    rw [hf]


private theorem punctured_degree (j : ℕ) (hj : j=1 ∨ j=2) :
    (Finsupp.onFinset Finset.univ (fun i : Fin 13 => if i.val=j then 0 else 12) (by simp)).degree = (13:ℕ).choose 2 + (12:ℕ).choose 2 := by
  simp only [Finsupp.degree_eq_sum,Finsupp.onFinset_apply]
  rcases hj with rfl | rfl <;> decide +kernel

private theorem twentyfour_ne_zero (p : ℕ) [Fact p.Prime] (hp : 13 < p) :
    (24 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 24 := Int.natCast_dvd_natCast.mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (24 : ℤ) p).mp (by simpa using h))
  have hpr : p.Prime := Fact.out
  rw [show (24:ℕ)=2^3*3 by decide] at hd
  rcases hpr.dvd_mul.mp hd with ha | hb
  · have hp2 := Nat.le_of_dvd (by decide : 0 < 2) (hpr.dvd_of_dvd_pow ha)
    omega
  · have hp3 := Nat.le_of_dvd (by decide : 0 < 3) hb
    omega

private theorem cast_or_of_bezout (p : ℕ) [Fact p.Prime] (hp : 13 < p)
    (a b : ℤ) (hab : 334115156082933872 * a - 605980644307726881 * b = 24) :
    (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 := by
  by_contra! hz
  have hm := congrArg (Int.castRingHom (ZMod p)) hab
  change (Int.castRingHom (ZMod p)) (334115156082933872 * a - 605980644307726881 * b) =
    (Int.castRingHom (ZMod p)) (24 : ℤ) at hm
  simp only [map_sub, map_mul, Int.coe_castRingHom, hz.1, hz.2, mul_zero, sub_zero] at hm
  exact twentyfour_ne_zero p hp (by simpa only [Int.cast_ofNat] using hm.symm)

private theorem bridge_integer_coefficient (p m : ℕ) [Fact p.Prime] (A : Finset (ZMod p))
    (hc : A.card = m + 1) (hA : ∀ a ∈ A, a ≠ 0) (t : Fin (m + 1) →₀ ℕ)
    (ht : let P : MvPolynomial (Fin (m + 1)) ℤ :=
      (∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1)) *
      (∏ ij ∈ ((Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => ij.1 < ij.2)),
       (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) ℤ))).take (ij.2.succ.val+1)).sum -
        ((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) ℤ))).take (ij.1.castSucc.val+1)).sum))
      (↑(P.coeff t) : ZMod p) ≠ 0)
    (hdt : t.degree = (m+1).choose 2 + m.choose 2) (htk : ∀ i, t i < m+1) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  apply bridge_of_coefficient p m A hc hA t _ hdt htk
  rw [← map_poly m p, MvPolynomial.coeff_map]
  exact ht

private theorem prime_lower_at_size_thirteen (p : ℕ) [Fact p.Prime]
    (A : Finset (ZMod p)) (hcard : A.card = 13) (hA : ∀ a ∈ A, a ≠ 0) : 13 < p := by
  have pp : p.Prime := Fact.out
  let _ : NeZero p := ⟨pp.ne_zero⟩
  have hsub : A ⊆ (Finset.univ : Finset (ZMod p)).erase 0 := by
    intro a ha
    simp [hA a ha]
  have hp' : A.card ≤ p - 1 := by simpa [ZMod.card] using Finset.card_le_card hsub
  omega

private theorem paired_integer_bridge (p m : ℕ) [Fact p.Prime] (A : Finset (ZMod p))
    (hc : A.card = m+1) (hA : ∀ a ∈ A, a ≠ 0) (hp : 13 < p)
    (e1 e2 : Fin (m+1) →₀ ℕ)
    (hb : let P : MvPolynomial (Fin (m + 1)) ℤ :=
      (∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1)) *
      (∏ ij ∈ ((Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => ij.1 < ij.2)),
       (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) ℤ))).take (ij.2.succ.val+1)).sum -
        ((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) ℤ))).take (ij.1.castSucc.val+1)).sum))
      334115156082933872 * P.coeff e1 - 605980644307726881 * P.coeff e2 = 24)
    (hd1 : e1.degree = (m+1).choose 2 + m.choose 2) (ht1 : ∀ i, e1 i < m+1)
    (hd2 : e2.degree = (m+1).choose 2 + m.choose 2) (ht2 : ∀ i, e2 i < m+1) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  dsimp only at hb
  rcases cast_or_of_bezout p hp _ _ hb with hne | hne
  · exact bridge_integer_coefficient p m A hc hA e1 hne hd1 ht1
  · exact bridge_integer_coefficient p m A hc hA e2 hne hd2 ht2

/-- A size-thirteen integer coefficient certificate. The combination 24
cannot be zero in a prime field containing 13 distinct nonzero elements. -/
def H1 : Prop :=
  let P : MvPolynomial (Fin 13) ℤ := (∏ ij ∈ ((Finset.univ : Finset (Fin 13 × Fin 13)).filter (fun ij => ij.1 < ij.2)),
    (X ij.2 - X ij.1)) *
    (∏ ij ∈ ((Finset.univ : Finset (Fin 12 × Fin 12)).filter (fun ij => ij.1 < ij.2)),
    (((List.ofFn (fun j : Fin 13 => (X j : MvPolynomial (Fin 13) ℤ))).take (ij.2.succ.val+1)).sum -
      ((List.ofFn (fun j : Fin 13 => (X j : MvPolynomial (Fin 13) ℤ))).take (ij.1.castSucc.val+1)).sum))
    let e (j : ℕ) : Fin 13 →₀ ℕ := Finsupp.onFinset Finset.univ (fun i : Fin 13 => if i.val=j then 0 else 12) (by simp)
    334115156082933872 * P.coeff (e 1) -
      605980644307726881 * P.coeff (e 2) = (24 : ℤ)

/-- Larger sets, independently of the size-thirteen calculation. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), 14 ≤ A.card →
    (∀ a ∈ A, a ≠ 0) →
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

theorem main : H1 → H2 → OMA.R_erdos_475_R1.H2 := by
  intro cert larger p _ A hcard hA
  by_cases h13 : A.card = 13
  · let e (j : ℕ) : Fin 13 →₀ ℕ :=
      Finsupp.onFinset Finset.univ (fun i : Fin 13 => if i.val=j then 0 else 12) (by simp)
    exact paired_integer_bridge p 12 A h13 hA (prime_lower_at_size_thirteen p A h13 hA)
      (e 1) (e 2) cert (punctured_degree 1 (Or.inl rfl)) (lt_e 13 1 (by decide))
      (punctured_degree 2 (Or.inr rfl)) (lt_e 13 2 (by decide))
  · exact larger p A (by omega) hA

end OMA.R_erdos_475_R1_H2_R1

