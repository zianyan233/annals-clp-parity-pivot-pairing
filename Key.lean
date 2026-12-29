import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Finset Matrix
open scoped BigOperators
noncomputable section
namespace Budget
abbrev F := ZMod 2
variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]
abbrev Cube (n : ℕ) := Fin n → F
abbrev Part (n : ℕ) := Finset (Fin n)
def mon (x : Cube n) (s : Part n) := ∏ i ∈ s, x i
def ev (x : X → Cube n) (r : X → F) (s : Part n) := ∑ i, r i * mon (x i) s

theorem bit (a b : F) : a + (1+b) = if a = b then 1 else 0 := by
  revert a b; decide

theorem detect (x : X → Cube n) (hx : Function.Injective x)
    (r : X → F) (hr : ∃ i, r i ≠ 0) : ∃ s, ev x r s ≠ 0 := by
  obtain ⟨j,hj⟩ := hr
  have h : (∑ i, r i * ∏ k, (x i k + (1+x j k))) = r j := by
    simp_rw [bit, Fintype.prod_ite_zero, ← funext_iff, hx.eq_iff]
    simp
  rw [← h] at hj
  simp_rw [Fintype.prod_add, mul_sum] at hj
  rw [sum_comm] at hj
  obtain ⟨s,_,hs⟩ := exists_ne_zero_of_sum_ne_zero hj
  refine ⟨s,fun e => hs ?_⟩
  simp_rw [← mul_assoc, ← sum_mul]
  unfold ev mon at e
  rw [e,zero_mul]

theorem transversal (A : Matrix X X F) (h : A.det ≠ 0) :
    ∃ p : Equiv.Perm X, ∀ i, A (p i) i ≠ 0 := by
  rw [det_apply'] at h
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨p,fun i e => hp (by rw [prod_eq_zero (f:=fun k => A (p k) k) (mem_univ i) e,mul_zero])⟩

def cost (s : Part n) : ℕ :=
  s.card * Fintype.card (Part n) + (Fintype.equivFin (Part n) s).val

lemma cost_lt {s t : Part n} (h : s.card < t.card) : cost s < cost t := by
  have a := Nat.mul_le_mul_right (Fintype.card (Part n)) h
  rw [Nat.succ_mul] at a
  unfold cost
  have b := (Fintype.equivFin (Part n) s).isLt
  omega

lemma cost_inj : Function.Injective (cost (n:=n)) := by
  intro s t h
  have c : s.card = t.card := by
    rcases lt_trichotomy s.card t.card with a|a|a
    · exact False.elim ((cost_lt a).ne h)
    · exact a
    · exact False.elim ((cost_lt a).ne h.symm)
  unfold cost at h
  rw [c] at h
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))

theorem echelon (x : X → Cube n) (hx : Function.Injective x) :
    ∃ (A : Matrix X X F) (p : X → Part n), A.det ≠ 0 ∧ Function.Injective p ∧
      ∀ i s, ev x (A i) s ≠ 0 → (p i).card ≤ s.card := by
  classical
  let R := {r : X → F // ∃ i, r i ≠ 0}
  have minr (r : R) : ∃ s, ev x r.val s ≠ 0 ∧
      ∀ t, ev x r.val t ≠ 0 → cost s ≤ cost t := by
    obtain ⟨s,hs⟩ := detect x hx r.val r.property
    obtain ⟨a,ha,hm⟩ := exists_min_image (univ.filter (fun t => ev x r.val t ≠ 0))
      cost ⟨s,by simp [hs]⟩
    exact ⟨a,(mem_filter.mp ha).2,fun t ht => hm t (by simp [ht])⟩
  choose q hq hmin using minr
  let G := {A : Matrix X X F // A.det ≠ 0}
  let rowG : G → X → R := fun A i => ⟨A.val i, by
    by_contra! h; exact A.property (det_eq_zero_of_row_eq_zero i h)⟩
  obtain ⟨A,_,ha⟩ := exists_max_image (univ : Finset G)
    (fun M => ∑ k, cost (q (rowG M k))) ⟨⟨1,by simp⟩,mem_univ _⟩
  refine ⟨A.val,fun i => q (rowG A i),A.property,?_,?_⟩
  · intro i j e
    by_contra ne
    let B : G := ⟨A.val.updateRow i (A.val i + A.val j), by
      rw [det_updateRow_add_self _ ne]; exact A.property⟩
    have eb (s : Part n) : ev x (rowG B i).val s =
        ev x (rowG A i).val s + ev x (rowG A j).val s := by
      change ev x (A.val.updateRow i _ i) s = _
      rw [updateRow_self]
      simp [ev,rowG,add_mul,sum_add_distrib]
    have gt : cost (q (rowG A i)) < cost (q (rowG B i)) := by
      have nz := hq (rowG B i)
      rw [eb] at nz
      refine lt_of_le_of_ne ?_ ?_
      · by_cases a : ev x (rowG A i).val (q (rowG B i)) = 0
        · rw [a, zero_add] at nz
          rw [show q (rowG A i) = q (rowG A j) from e]
          exact hmin _ _ nz
        · exact hmin _ _ a
      · intro ce
        have f := cost_inj ce
        rw [← f] at nz
        have t := hq (rowG A j)
        rw [← show q (rowG A i) = q (rowG A j) from e] at t
        have z (a b : F) : a ≠ 0 → b ≠ 0 → a+b = 0 := by revert a b; decide
        exact nz (z _ _ (hq _) t)
    apply (ha B (mem_univ _)).not_gt
    refine sum_lt_sum (fun k _ => ?_) ⟨i,mem_univ _,gt⟩
    by_cases ki : k = i
    · subst k; exact gt.le
    · have m : rowG B k = rowG A k := Subtype.ext (updateRow_ne ki)
      rw [m]
  · intro i s h
    exact le_of_not_gt (fun a => (cost_lt a).not_ge (hmin (rowG A i) s h))

omit [DecidableEq X] in
lemma sift {Y : Type} [Fintype Y] (s : Part n)
    (x : X → Cube n) (y : Y → Cube n) (r : X → F) (w : Y → F)
    (h : (∑ j, w j * ∑ i, r i * ∏ k ∈ s, (x i k + y j k)) ≠ 0) :
    ∃ t ⊆ s, ev x r t ≠ 0 ∧ (∑ j, w j * ∏ k ∈ s \ t, y j k) ≠ 0 := by
  have hh (j : Y) : (∑ i, r i * ∏ k ∈ s, (x i k + y j k)) =
      ∑ t ∈ s.powerset, ev x r t * ∏ k ∈ s \ t, y j k := by
    simp_rw [prod_add, mul_sum]
    rw [sum_comm]
    simp [ev,mon,sum_mul,mul_assoc]
  simp_rw [hh, mul_sum] at h
  rw [sum_comm] at h
  obtain ⟨t,ht,hn⟩ := exists_ne_zero_of_sum_ne_zero h
  simp_rw [mul_left_comm (w _) (ev x r t), ← mul_sum] at hn
  exact ⟨t,mem_powerset.mp ht,left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩

variable {B : Type} [Fintype B] [DecidableEq B]

def kernel (c d u v : Cube n) : F :=
  ∏ k, (c k + (u k + (v k + (1 + d k))))

theorem pack (c : B → Cube n) (b : B) (x : X → Cube n)
    (h : ∀ a i j, kernel (c a) (c b) (x i) (x j) =
      if a=b then (if i=j then 1 else 0) else 0)
    (r : B → F) (hr : r b ≠ 0) (s : Part n)
    (hs : ∀ t, ev c r t ≠ 0 → s.card ≤ t.card) :
    ∃ (p : X → Part n) (σ : Equiv.Perm X), Function.Injective p ∧
      ∀ i, s.card + (p (σ i)).card + (p i).card ≤ n := by
  have hx : Function.Injective x := by
    intro i j e
    have a := h b i j
    rw [e,h b j j] at a
    by_contra ne
    simp [ne] at a
  obtain ⟨A,p,ha,hp,lo⟩ := echelon x hx
  obtain ⟨σ,hσ⟩ := transversal (A * Aᵀ) (by rw [det_mul,det_transpose]; exact mul_ne_zero ha ha)
  refine ⟨p,σ,hp,fun i => ?_⟩
  let y : X × X → Cube n := fun z k => x z.2 k + (x z.1 k + (1 + c b k))
  let w : X × X → F := fun z => A i z.1 * A (σ i) z.2
  have nz : (∑ z, w z * ∑ a, r a * ∏ k, (c a k + y z k)) ≠ 0 := by
    change (∑ z : X × X, w z * ∑ a, r a * kernel (c a) (c b) (x z.2) (x z.1)) ≠ 0
    have eq : (∑ z : X × X, w z * ∑ a, r a * kernel (c a) (c b) (x z.2) (x z.1)) =
        (A * Aᵀ) (σ i) i * r b := by
      rw [Matrix.mul_apply]; simp [Fintype.sum_prod_type,h,w,mul_sum,mul_comm]
    rw [eq]; exact mul_ne_zero (hσ i) hr
  obtain ⟨t,_,ht,nt⟩ := sift univ c y r w nz
  let z : X → Cube n := fun j k => x j k + (1 + c b k)
  have nz' : (∑ j, A i j * ∑ l, A (σ i) l * ∏ k ∈ univ \ t, (x l k + z j k)) ≠ 0 := by
    rw [Fintype.sum_prod_type] at nt
    simpa only [w,y,z,mul_assoc,mul_sum] using nt
  obtain ⟨u,hu,he,nu⟩ := sift (univ \ t) x z (A (σ i)) (A i) nz'
  simp only [z,prod_add (x _) (fun k => 1 + c b k),mul_sum] at nu
  rw [sum_comm] at nu
  obtain ⟨v,hv,nv⟩ := exists_ne_zero_of_sum_ne_zero nu
  simp_rw [← mul_assoc, ← sum_mul] at nv
  have a := hs t ht
  have d := lo (σ i) u he
  have e := lo i v (left_ne_zero_of_mul nv)
  have f := card_le_card (mem_powerset.mp hv)
  rw [card_sdiff_of_subset hu,card_sdiff_of_subset (subset_univ t),card_univ,Fintype.card_fin] at f
  have g := card_le_card hu
  rw [card_sdiff_of_subset (subset_univ t),card_univ,Fintype.card_fin] at g
  have j := card_le_univ t
  rw [Fintype.card_fin] at j
  omega

omit [DecidableEq X] in
theorem partition_bound (p : X → Part n) (hp : Function.Injective p)
    (t : ℝ) (ht : 0 ≤ t) : ∑ i, t ^ (p i).card ≤ (1+t)^n := by
  have h : ∑ s : Part n, t ^ s.card = (1+t)^n := by
    have a := Fintype.prod_add (fun _ : Fin n => t) (fun _ => (1:ℝ))
    simpa [add_comm] using a.symm
  rw [← h, ← sum_image (f:=fun s : Part n => t ^ s.card) hp.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact pow_nonneg ht _)

omit [DecidableEq X] in
theorem pair_bound (p : X → Part n) (σ : Equiv.Perm X) (hp : Function.Injective p)
    (d : ℕ) (hc : ∀ i, d + (p (σ i)).card + (p i).card ≤ n)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (Fintype.card X : ℝ) * t^n ≤ t^d * (1+t^2)^n := by
  have h (i : X) :
      t^n ≤ t^d * ((t^2)^(p (σ i)).card + (t^2)^(p i).card) / 2 := by
    apply (pow_le_pow_of_le_one ht ht' (hc i)).trans
    rw [pow_add,pow_add,← pow_mul,← pow_mul,Nat.mul_comm 2,Nat.mul_comm 2,pow_mul,pow_mul]
    nlinarith [mul_nonneg (pow_nonneg ht d)
      (sq_nonneg (t^(p (σ i)).card - t^(p i).card))]
  have g := sum_le_sum (s:=univ) (fun i _ => h i)
  simp only [div_eq_mul_inv] at g
  rw [sum_const,card_univ,nsmul_eq_mul,← sum_mul,← mul_sum,sum_add_distrib,
    Equiv.sum_comp σ (fun j => (t^2)^(p j).card)] at g
  apply g.trans
  nlinarith [mul_le_mul_of_nonneg_left (partition_bound p hp (t^2) (sq_nonneg t)) (pow_nonneg ht d)]

theorem budget (c : B → Cube n) (hc : Function.Injective c)
    (Y : B → Type) [∀ b, Fintype (Y b)] [∀ b, DecidableEq (Y b)]
    (x : ∀ b, Y b → Cube n)
    (h : ∀ b a (i j : Y b), kernel (c a) (c b) (x b i) (x b j) =
      if a=b then (if i=j then 1 else 0) else 0)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (Fintype.card (Sigma Y) : ℝ) * t^n ≤ ((1+t)*(1+t^2))^n := by
  obtain ⟨A,p,ha,hp,lo⟩ := echelon c hc
  obtain ⟨π,hπ⟩ := transversal A ha
  have localB (b : B) :
      (Fintype.card (Y b) : ℝ) * t^n ≤ t^(p (π b)).card * (1+t^2)^n := by
    obtain ⟨q,σ,hq,hσ⟩ := pack c b (x b) (h b) (A (π b)) (hπ b) (p (π b)) (lo (π b))
    exact pair_bound q σ hq _ hσ t ht ht'
  rw [Fintype.card_sigma,Nat.cast_sum,sum_mul,mul_pow]
  apply (sum_le_sum (fun i _ => localB i)).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (partition_bound (p ∘ π) (hp.comp π.injective) t ht)
    (pow_nonneg (add_nonneg zero_le_one (sq_nonneg t)) _)

abbrev Four (n : ℕ) := Fin n → ZMod 4
def low (x : ZMod 4) : F := x.val
def high (x : ZMod 4) : F := (x.val / 2 : ℕ)
def parity (v : Four n) : Cube n := fun k => low (v k)
def digit (v : Four n) : Cube n := fun k => high (v k)

theorem carry (a b c : ZMod 4) (h : low a = low b) :
    low c + (high a + (high b + (1 + low a))) =
    if a+b=c+c then 1 else 0 := by
  revert a b c; decide

theorem eqtest (u v w : Four n) (h : parity u = parity v) :
    kernel (parity w) (parity u) (digit u) (digit v) =
    if u+v=w+w then 1 else 0 := by
  unfold kernel
  have e (k : Fin n) : parity w k + (digit u k + (digit v k + (1 + parity u k))) =
      if (u+v) k = (w+w) k then 1 else 0 :=
    carry _ _ _ (congrFun h k)
  simp_rw [e,Fintype.prod_ite_zero,← funext_iff,prod_const_one]

def Free (A : Finset (Four n)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → a+b ≠ c+c

theorem clp_parametric (A : Finset (Four n)) (h : Free A)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    (A.card : ℝ) ≤ ((1+t)*(1+t^2)/t)^n := by
  classical
  let C := A.image parity
  let f : A → C := fun a => ⟨parity a.val,mem_image_of_mem _ a.property⟩
  let Y := fun b : C => {a : A // f a = b}
  let x : ∀ b, Y b → Cube n := fun _ i => digit i.val.val
  have test (b a : C) (i j : Y b) : kernel a.val b.val (x b i) (x b j) =
      if a=b then (if i=j then 1 else 0) else 0 := by
    obtain ⟨w,hw,he⟩ := mem_image.mp a.property
    have hi : parity i.val.val = b.val := congrArg Subtype.val i.property
    have hj : parity j.val.val = b.val := congrArg Subtype.val j.property
    have m : i.val.val + j.val.val = w+w ↔ a=b ∧ i=j := by
      constructor
      · intro e
        have eq : i.val.val = j.val.val := by
          by_contra ne
          apply h _ i.val.property _ j.val.property _ hw ne _ _ e
          · intro g; rw [g] at e; exact ne (g.trans (add_left_cancel e).symm)
          · intro g; rw [g] at e; exact ne ((add_right_cancel e).trans g.symm)
        rw [← eq] at e
        have bitEq (u v : ZMod 4) : u+u=v+v ↔ low u = low v := by revert u v; decide
        have pe : parity i.val.val = parity w := funext fun k =>
          (bitEq _ _).mp (congrFun e k)
        exact ⟨Subtype.ext (he.symm.trans (pe.symm.trans hi)),Subtype.ext (Subtype.ext eq)⟩
      · rintro ⟨e,g⟩
        rw [g]
        have p := hj.trans ((congrArg Subtype.val e).symm.trans he.symm)
        have bitEq (u v : ZMod 4) : low u = low v → u+u=v+v := by revert u v; decide
        exact funext fun k => bitEq _ _ (congrFun p k)
    change kernel a.val b.val (digit i.val.val) (digit j.val.val) = _
    rw [← he,← hi,eqtest _ _ _ (hi.trans hj.symm)]
    by_cases e : a = b <;> simp [m,e]
  have r := budget (fun a : C => a.val) Subtype.val_injective Y x test t ht.le ht'
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_coe] at r
  rw [div_pow,le_div_iff₀ (pow_pos ht _)]
  exact r

open Real
def entropy (p : ℝ) := -p * log p - (1-p)*log (1-p)
def H (p : ℝ) := entropy p / log 2
def objective (e : ℝ) := (H (1/2-e) + H (2*e))/2
def values : Set ℝ := objective '' Set.Ioo 0 (1/4)

lemma tangent (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p * (log q - log p) ≤ q - p := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  rw [log_div hq.ne' hp.ne',mul_sub p (q / p) 1,mul_div_cancel₀ q hp.ne',mul_one] at h
  exact h

lemma entropy_le (p t : ℝ) (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) :
    entropy p ≤ log (1+t) - p * log t := by
  have a := tangent p (t/(1+t)) hp (by positivity)
  have b := tangent (1-p) (1/(1+t)) (by linarith) (by positivity)
  rw [log_div ht.ne' (by positivity)] at a
  rw [log_div one_ne_zero (by positivity),log_one] at b
  have h : t/(1+t)+1/(1+t)=1 := by field_simp; ring
  unfold entropy
  linarith

lemma entropy_eq (t : ℝ) (ht : 0 < t) :
    entropy (t/(1+t)) = log (1+t) - t/(1+t) * log t := by
  have h : 1-t/(1+t)=1/(1+t) := by field_simp; ring
  unfold entropy
  rw [h,log_div ht.ne' (by positivity),log_div one_ne_zero (by positivity),log_one]
  have z := congrArg (fun x => x * log (1+t)) h
  linarith

lemma root_exists : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2*t^3+t^2=1 := by
  have c : Continuous (fun t : ℝ => 2*t^3+t^2) :=
    (continuous_const.mul (continuous_id.pow 3)).add (continuous_id.pow 2)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    c.continuousOn (show (1:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num,by norm_num⟩)
  change 2*t^3+t^2=1 at he
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_,he⟩
  · intro e; rw [← e] at he; norm_num at he
  · intro e; rw [e] at he; norm_num at he

lemma scaled (e : ℝ) :
    objective e * log 4 = entropy (1/2-e) + entropy (2*e) := by
  have h : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have nz : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [h]
  unfold objective H
  field_simp

lemma endpoint : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    IsGreatest values (sSup values) ∧ (1+t)*(1+t^2)/t = (4:ℝ) ^ sSup values := by
  obtain ⟨t,ht,hu,he⟩ := root_exists
  let e := t/(1+t)/2
  have e1 : 2*e = t/(1+t) := by unfold e; ring
  have e2 : 1/2-e = t^2/(1+t^2) := by
    unfold e
    field_simp
    linarith
  have e0 : e ∈ Set.Ioo (0:ℝ) (1/4) := by
    unfold e
    exact ⟨by positivity, by field_simp; linarith⟩
  have z : objective e * log 4 = log (1+t) + log (1+t^2) - log t := by
    rw [scaled,e2,e1,entropy_eq _ (by positivity),entropy_eq _ ht,log_pow,← e1,← e2]
    push_cast
    ring
  have m : IsGreatest values (objective e) := by
    refine ⟨⟨e,e0,rfl⟩,?_⟩
    rintro _ ⟨u,⟨a,b⟩,rfl⟩
    apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ) < 4))
    rw [z,scaled]
    have h := entropy_le (1/2-u) (t^2) (by linarith) (by linarith) (by positivity)
    rw [log_pow] at h
    push_cast at h
    have j := entropy_le (2*u) t (by linarith) (by linarith) ht
    linarith
  refine ⟨t,ht,hu.le,?_⟩
  rw [m.csSup_eq]
  refine ⟨m,Real.log_injOn_pos (by rw [Set.mem_Ioi]; positivity)
    (by rw [Set.mem_Ioi]; positivity) ?_⟩
  rw [log_div (by positivity) ht.ne',log_mul (by positivity) (by positivity),
    log_rpow (by norm_num),z]

def gamma : ℝ := sSup values

theorem clp_theorem_1 (A : Finset (Four n)) (h : Free A) :
    IsGreatest values gamma ∧ (A.card : ℝ) ≤ (4:ℝ) ^ (gamma * n) := by
  obtain ⟨t,ht,hu,m,e⟩ := endpoint
  refine ⟨m,?_⟩
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4),gamma,← e]
  exact clp_parametric A h t ht hu

#print axioms detect
#print axioms transversal
#print axioms echelon
#print axioms sift
#print axioms pack
#print axioms pair_bound
#print axioms budget
#print axioms eqtest
#print axioms clp_parametric
#print axioms endpoint
#print axioms clp_theorem_1
end Budget
