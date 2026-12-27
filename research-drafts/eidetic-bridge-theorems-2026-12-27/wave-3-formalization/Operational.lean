import Std

/-!
# Operational content of Bridge A
Jason Gray and Nick Etz, with OpenAI Codex assistance.
Standalone Lean 4.36.0. A list of weighted atoms is a finite measure
(repeated atoms add). No finiteness assumption on the type of constraints.
-/
namespace ArchitectureOfWalls.Operational

section Selection
variable {X A Z : Type}

/-- A bad observation fiber contains a finite defeating family, minimal
under taking subfamilies. Minimality compares supports, ignoring repeats. -/
def Defeats (G : X → A → Prop) (u : List X) : Prop :=
  ∀ a, ∃ x ∈ u, ¬ G x a

def Minimal (G : X → A → Prop) (u : List X) : Prop :=
  Defeats G u ∧ ∀ v : List X, v ⊆ u → Defeats G v → u ⊆ v

theorem extract_minimal (G : X → A → Prop) (u : List X) (h : Defeats G u) :
    ∃ v : List X, v ⊆ u ∧ Minimal G v := by
  classical
  by_cases hm : Minimal G u
  · exact ⟨u, fun _ hx => hx, hm⟩
  have bad : ∃ v : List X, v ⊆ u ∧ Defeats G v ∧ ¬ u ⊆ v := by
    apply Classical.byContradiction
    intro hn
    exact hm ⟨h, fun v hv hd => Classical.byContradiction fun he => hn ⟨v,hv,hd,he⟩⟩
  obtain ⟨v, hv, hd, he⟩ := bad
  let w := u.filter fun x => decide (x ∈ v)
  have sub : w.Sublist u := List.filter_sublist
  have shorter : w.length < u.length := by
    have ne : w ≠ u := by
      intro eq
      apply he
      intro x hx
      have hw : x ∈ w := eq.symm ▸ hx
      exact of_decide_eq_true (List.mem_filter.mp hw).2
    exact Nat.lt_of_le_of_ne sub.length_le (fun hl => ne (sub.eq_of_length hl))
  have hw : Defeats G w := by
    intro a
    obtain ⟨x, hx, hx'⟩ := hd a
    exact ⟨x, List.mem_filter.mpr ⟨hv hx, decide_eq_true hx⟩, hx'⟩
  obtain ⟨s, hs, hm'⟩ := extract_minimal G w hw
  exact ⟨s, fun _ hi => sub.subset (hs hi), hm'⟩
termination_by u.length
decreasing_by exact shorter

/-- A reading relation can describe either a deterministic tuple or all
observations within the allowed noise. X may already be restricted to a tail. -/
theorem selection_iff (actions : List A) (all : ∀ a, a ∈ actions)
    (G : X → A → Prop) (obs : X → Z → Prop) :
    (∃ f : Z → A, ∀ x z, obs x z → G x (f z)) ↔
    (∀ u, Minimal G u → ∀ z, ¬ ∀ x ∈ u, obs x z) := by
  constructor
  · rintro ⟨f,hf⟩ u hu z hz
    obtain ⟨x,hx,hb⟩ := hu.1 (f z)
    exact hb (hf x z (hz x hx))
  intro sep
  have localGood (z : Z) : ∃ a, ∀ x, obs x z → G x a := by
    apply Classical.byContradiction
    intro bad
    have fail (a : A) : ∃ x, obs x z ∧ ¬ G x a := by
      apply Classical.byContradiction
      intro hn
      exact bad ⟨a, fun x hx => Classical.byContradiction fun hg => hn ⟨x,hx,hg⟩⟩
    let g := fun a => Classical.choose (fail a)
    have spec (a : A) : obs (g a) z ∧ ¬ G (g a) a := Classical.choose_spec (fail a)
    have hd : Defeats G (actions.map g) :=
      fun a => ⟨g a,List.mem_map.mpr ⟨a,all a,rfl⟩,(spec a).2⟩
    obtain ⟨v,hv,hm⟩ := extract_minimal G _ hd
    apply sep v hm z
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (hv hx)
    exact (spec a).1
  exact ⟨fun z => Classical.choose (localGood z),
    fun x z => Classical.choose_spec (localGood z) x⟩

/-- The same fixed probe family works at every input exactly when it
meets each minimal group's probe row. The domain X can be any tail. -/
theorem selector_iff_transversal {P Y : Type} (actions : List A)
    (all : ∀ a, a ∈ actions) (a₀ : A) (G : X → A → Prop)
    (q : P → X → Y) (keep : P → Prop) :
    (∃ f : ({p // keep p} → Y) → A, ∀ x, G x (f (fun p => q p.val x))) ↔
    (∀ u, Minimal G u → ∃ p, keep p ∧
      ∃ x ∈ u, ∃ y ∈ u, q p x ≠ q p y) := by
  let read := fun (x : X) (p : {p // keep p}) => q p.val x
  have eq := selection_iff actions all G (fun x z => read x = z)
  constructor
  · rintro ⟨f,hf⟩ u hu
    obtain ⟨x,hx,_⟩ := hu.1 a₀
    apply Classical.byContradiction
    intro hn
    apply eq.mp ⟨f,fun x z h => h ▸ (show G x (f (read x)) from hf x)⟩ u hu (read x)
    intro y hy
    funext p
    exact Classical.byContradiction fun h => hn ⟨p.val,p.property,y,hy,x,hx,h⟩
  · intro hh
    have sep : ∀ u, Minimal G u → ∀ z, ¬ ∀ x ∈ u, read x = z := by
      intro u hu z hz
      obtain ⟨p,hp,x,hx,y,hy,hne⟩ := hh u hu
      exact hne (congrFun ((hz x hx).trans (hz y hy).symm) ⟨p,hp⟩)
    obtain ⟨f,hf⟩ := eq.mpr sep
    exact ⟨f,fun x => hf x (read x) rfl⟩
end Selection

open Std Lean.Grind
variable {P E R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

abbrev Mix (R P : Type) := List (R × P)

def eval (f : P → R) : Mix R P → R
  | [] => 0
  | (a,p) :: xs => a * f p + eval f xs

def mass (x : Mix R P) := eval (fun _ => (1 : R)) x
def Good (x : Mix R P) := ∀ u ∈ x, (0 : R) ≤ u.1
def scale (t : R) (x : Mix R P) : Mix R P := x.map fun u => (u.1 * t, u.2)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem eval_scale (f : P → R) (t : R) (x : Mix R P) :
    eval f (scale t x) = eval f x * t := by
  induction x with
  | nil => simp [scale, eval, Semiring.zero_mul]
  | cons u x ih =>
    rcases u with ⟨a,p⟩
    change a * t * f p + eval f (scale t x) = (a * f p + eval f x) * t
    rw [ih, Semiring.right_distrib, Semiring.mul_assoc, CommSemiring.mul_comm t,
      Semiring.mul_assoc]

theorem good_scale {x : Mix R P} (h : Good x) {t : R} (ht : 0 < t) :
    Good (scale t x) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  exact OrderedRing.mul_nonneg (h v hv) (Preorder.le_of_lt ht)

theorem eval_mono {x : Mix R P} (h : Good x) {f g : P → R} (le : ∀ p, f p ≤ g p) :
    eval f x ≤ eval g x := by
  induction x with
  | nil => exact Std.le_refl _
  | cons u x ih =>
    rcases u with ⟨a,p⟩
    exact OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left (le p)
      (h (a,p) (by simp))) (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

/-- A feasible budget B for arbitrary services and row demands. -/
def Cover (s : E → P → R) (d : E → R) (w : P → R) (B : R) (x : Mix R P) :=
  Good x ∧ eval w x ≤ B ∧ ∀ e, d e ≤ eval (s e) x

/-- t is the certified worst service per unit demand. -/
def Trial (s : E → P → R) (d : E → R) (w : P → R) (B t : R) (q : Mix R P) :=
  Good q ∧ mass q = 1 ∧ eval w q ≤ B * t ∧ ∀ e, d e * t ≤ eval (s e) q

/-- Exact normalized budget equivalence, retaining the total mass constraint
for a prescribed service rate. No optimization or LP duality oracle. -/
theorem fixed_mass_iff (s : E → P → R) (d : E → R) (w : P → R) (B t : R) (ht : 0 < t) :
    (∃ x, Cover s d w B x ∧ mass x * t = 1) ↔ ∃ q, Trial s d w B t q := by
  have hn := Preorder.le_of_lt ht
  have cancel (a : R) : a * t * t⁻¹ = a := by
    rw [Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt ht), Semiring.mul_one]
  constructor
  · rintro ⟨x,⟨hg,hb,hs⟩,hm⟩
    refine ⟨scale t x,good_scale hg ht,?_,?_,?_⟩
    · unfold mass
      rw [eval_scale]
      exact hm
    · rw [eval_scale]
      exact OrderedRing.mul_le_mul_of_nonneg_right hb hn
    · intro e
      rw [eval_scale]
      exact OrderedRing.mul_le_mul_of_nonneg_right (hs e) hn
  · rintro ⟨q,hg,hm,hb,hs⟩
    have hi := Field.IsOrdered.inv_pos_iff.mpr ht
    have hp := Preorder.le_of_lt hi
    refine ⟨scale t⁻¹ q,⟨good_scale hg hi,?_,?_⟩,?_⟩
    · rw [eval_scale, ← cancel B]
      exact OrderedRing.mul_le_mul_of_nonneg_right hb hp
    · intro e
      rw [eval_scale, ← cancel (d e)]
      exact OrderedRing.mul_le_mul_of_nonneg_right (hs e) hp
    · unfold mass at *
      rw [eval_scale, hm, Semiring.one_mul, Field.inv_mul_cancel (Preorder.ne_of_gt ht)]

theorem normalized_iff (s : E → P → R) (d : E → R) (w : P → R) (B : R) :
    (∃ x, Cover s d w B x ∧ 0 < mass x) ↔
      ∃ t, 0 < t ∧ ∃ q, Trial s d w B t q := by
  constructor
  · rintro ⟨x,hx,hp⟩
    have hi := Field.IsOrdered.inv_pos_iff.mpr hp
    exact ⟨_,hi,(fixed_mass_iff s d w B _ hi).mp
      ⟨x,hx,Field.mul_inv_cancel (Preorder.ne_of_gt hp)⟩⟩
  · rintro ⟨t,ht,hq⟩
    obtain ⟨x,hx,hm⟩ := (fixed_mass_iff s d w B t ht).mpr hq
    have eq : mass x = t⁻¹ := by
      calc
        mass x = mass x * (t * t⁻¹) := by
          rw [Field.mul_inv_cancel (Preorder.ne_of_gt ht), Semiring.mul_one]
        _ = t⁻¹ := by rw [← Semiring.mul_assoc, hm, Semiring.one_mul]
    exact ⟨x,hx,eq.symm ▸ Field.IsOrdered.inv_pos_iff.mpr ht⟩

variable {Q : Type}

/-- Finite unnormalized refinement of a column. -/
def refineMix (k : Q → Mix R P) (q : Mix R Q) : Mix R P :=
  q.flatMap fun a => scale a.1 (k a.2)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem eval_append (f : P → R) (x y : Mix R P) :
    eval f (x ++ y) = eval f x + eval f y := by
  induction x with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons u x ih =>
    rcases u with ⟨a,p⟩
    rw [List.cons_append,eval,eval,ih,AddCommMonoid.add_assoc]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem eval_refine (f : P → R) (k : Q → Mix R P) (q : Mix R Q) :
    eval f (refineMix k q) = eval (fun b => eval f (k b)) q := by
  induction q with
  | nil => rfl
  | cons u q ih =>
    rcases u with ⟨a,b⟩
    change eval f (scale a (k b) ++ refineMix k q) = a * eval f (k b) + _
    rw [eval_append,eval_scale,ih,CommSemiring.mul_comm _ a]

theorem good_refine {k : Q → Mix R P} {q : Mix R Q}
    (hk : ∀ b, Good (k b)) (hq : Good q) : Good (refineMix k q) := by
  intro u hu
  obtain ⟨a,ha,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  exact OrderedRing.mul_nonneg (hk _ v hv) (hq _ ha)

/-- Column comparison. Every new column can be simulated at no greater
cost by a nonnegative combination of old columns with at least its service. -/
theorem simulate (s : E → P → R) (w : P → R) (r : E → Q → R) (c : Q → R)
    (k : Q → Mix R P) (hk : ∀ b, Good (k b))
    (hc : ∀ b, eval w (k b) ≤ c b) (hs : ∀ e b, r e b ≤ eval (s e) (k b))
    {d : E → R} {B : R} {q : Mix R Q} (h : Cover r d c B q) :
    Cover s d w B (refineMix k q) := by
  refine ⟨good_refine hk h.1, ?_, ?_⟩
  · rw [eval_refine]
    exact Std.le_trans (eval_mono h.1 hc) h.2.1
  · intro e
    rw [eval_refine]
    exact Std.le_trans (h.2.2 e) (eval_mono h.1 (hs e))

def units (R : Type) [Field R] (b : List P) : Mix R P := b.map (fun p => (1,p))
def hit (s : E → P → Bool) (e : E) (p : P) : R := if s e p then 1 else 0
def bat (s : E → P → Bool) (e : E) (b : List P) : R := if b.any (s e) then 1 else 0
def cost (w : P → R) (b : List P) := eval w (units R b)

theorem union_bound (s : E → P → Bool) (e : E) (b : List P) :
    bat s e b ≤ eval (hit s e) (units R b) := by
  induction b with
  | nil => simp [bat, units, eval]
  | cons p b ih =>
    change bat s e (p :: b) ≤ 1 * hit s e p + eval (hit s e) (units R b)
    rw [Semiring.one_mul]
    apply Std.le_trans _ (OrderedAdd.add_le_add (Std.le_refl _) ih)
    cases hp : s e p <;> cases hb : b.any (s e) <;>
      simp only [bat, hit, List.any_cons, hp, hb, Bool.true_or, Bool.false_or,
        ↓reduceIte, Bool.false_eq_true, AddCommMonoid.zero_add, AddCommMonoid.add_zero]
    all_goals grind

theorem batch_cover_iff (s : E → P → Bool) (d : E → R) (w : P → R) (B : R) :
    (∃ x, Cover (hit s) d w B x) ↔ (∃ y, Cover (bat s) d (cost w) B y) := by
  constructor
  · rintro ⟨x,hx⟩
    let k : P → Mix R (List P) := fun p => [(1,[p])]
    refine ⟨_,simulate (bat s) (cost w) (hit s) w k ?_ ?_ ?_ hx⟩
    · intro p v hv
      obtain rfl := List.mem_singleton.mp hv
      exact OrderedRing.zero_le_one
    · intro p
      simp [k,cost,units,eval,Semiring.one_mul,AddCommMonoid.add_zero,Std.le_refl]
    · intro e p
      simp [k,hit,bat,eval,Semiring.one_mul,AddCommMonoid.add_zero,Std.le_refl]
  · rintro ⟨y,hy⟩
    refine ⟨_,simulate (hit s) w (bat s) (cost w) (units R) ?_
      (fun _ => Std.le_refl _) (union_bound s) hy⟩
    intro b v hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact OrderedRing.zero_le_one

/-- Positive demand on just one row excludes the zero measure. -/
theorem positive_mass {s : E → P → R} {d : E → R} {w : P → R} {B : R}
    {x : Mix R P} (hx : Cover s d w B x) (e : E) (hd : 0 < d e)
    (hs : ∀ p, s e p ≤ 1) : 0 < mass x :=
  Preorder.lt_of_lt_of_le hd (Std.le_trans (hx.2.2 e) (eval_mono hx.1 hs))

/-- The LP and the normalized randomized batch model have the same
feasible budgets, including infima that are never achieved. -/
theorem normalized_batches_iff (s : E → P → Bool) (d : E → R) (w : P → R)
    (B : R) (e : E) (hd : 0 < d e) :
    (∃ x, Cover (hit s) d w B x) ↔
    ∃ t, 0 < t ∧ ∃ q, Trial (bat s) d (cost w) B t q := by
  rw [batch_cover_iff, ← normalized_iff]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,hx,positive_mass hx e hd ?_⟩
    intro b
    unfold bat
    split
    · exact Std.le_refl _
    · exact OrderedRing.zero_le_one
  · rintro ⟨x,hx,_⟩
    exact ⟨x,hx⟩

/-- Inserting idle probability scales all observables vanishing at idle. -/
theorem dilute (q : Mix R P) (hq : Good q) (hm : mass q = 1)
    (idle : P) (t : R) (ht : 0 < t) (hle : t ≤ 1) :
    ∃ y : Mix R P, Good y ∧ mass y = 1 ∧
      ∀ f : P → R, f idle = 0 → eval f y = eval f q * t := by
  refine ⟨(1-t,idle) :: scale t q, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with h|h
    · subst u
      exact OrderedAdd.sub_nonneg_iff.mpr hle
    · exact good_scale hq ht _ h
  · unfold mass at *
    rw [eval,eval_scale,hm,Semiring.one_mul,Semiring.mul_one]
    grind
  · intro f hf
    rw [eval,eval_scale,hf,Semiring.mul_zero,AddCommMonoid.zero_add]

/-- Sharp linear range at positive confidence. If rho is the least mass
of any cover within budget T, the trial price is at most t*T exactly when
rho*t <= 1. Use the empty batch as idle and T equal to the LP optimum. -/
theorem confidence_iff (s : E → P → R) (d : E → R) (w : P → R)
    (idle : P) (hw : w idle = 0) (hs : ∀ e, s e idle = 0)
    (T ρ t : R) (ht : 0 < t)
    (att : ∃ x, Cover s d w T x ∧ mass x = ρ)
    (least : ∀ x, Cover s d w T x → ρ ≤ mass x) :
    (∃ q, Trial s d w T t q) ↔ ρ * t ≤ 1 := by
  rw [← fixed_mass_iff s d w T t ht]
  constructor
  · rintro ⟨x,hx,he⟩
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right
      (least x hx) (Preorder.le_of_lt ht)) (by rw [he]; exact Std.le_refl _)
  · intro h
    obtain ⟨x,hx,hm⟩ := att
    let a := 1 * t⁻¹ - ρ
    have ha : 0 ≤ a := OrderedAdd.sub_nonneg_iff.mpr
      ((Field.IsOrdered.le_mul_inv_iff_mul_le _ _ ht).mpr h)
    refine ⟨(a,idle) :: x,⟨?_,?_,?_⟩,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with hu|hu
      · subst u; exact ha
      · exact hx.1 _ hu
    · rw [eval,hw,Semiring.mul_zero,AddCommMonoid.zero_add]
      exact hx.2.1
    · intro e
      rw [eval,hs e,Semiring.mul_zero,AddCommMonoid.zero_add]
      exact hx.2.2 e
    · unfold mass at hm ⊢
      rw [eval,Semiring.mul_one,hm]
      have id : a + ρ = t⁻¹ := by unfold a; grind
      rw [id, Field.inv_mul_cancel (Preorder.ne_of_gt ht)]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem eval_add (f g : P → R) (x : Mix R P) :
    eval (fun p => f p + g p) x = eval f x + eval g x := by
  induction x with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons u x ih =>
    rcases u with ⟨a,p⟩
    rw [eval,eval,eval,ih,Semiring.left_distrib]
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem eval_mul (a : R) (f : P → R) (x : Mix R P) :
    eval (fun p => a * f p) x = a * eval f x := by
  induction x with
  | nil => exact (Semiring.mul_zero a).symm
  | cons u x ih =>
    rcases u with ⟨b,p⟩
    rw [eval,eval,ih,Semiring.left_distrib,← Semiring.mul_assoc,
      CommSemiring.mul_comm b, Semiring.mul_assoc]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem eval_swap (s : E → P → R) (y : Mix R E) (x : Mix R P) :
    eval (fun e => eval (s e) x) y = eval (fun p => eval (fun e => s e p) y) x := by
  induction y with
  | nil =>
    change 0 = eval (fun _ => 0) x
    induction x with
    | nil => rfl
    | cons u x ih =>
      rcases u with ⟨b,p⟩
      rw [eval,Semiring.mul_zero,AddCommMonoid.zero_add]
      exact ih
  | cons u y ih =>
    rcases u with ⟨a,e⟩
    change a * eval (s e) x + _ =
      eval (fun p => a * s e p + eval (fun j => s j p) y) x
    rw [eval_add,eval_mul,ih]

/-- Each nonnegative packing certifies a lower bound for every covering
budget, without any assumption of strong duality. -/
theorem packing_bound {s : E → P → R} {d : E → R} {w : P → R}
    {x : Mix R P} {y : Mix R E} {B : R} (hx : Cover s d w B x)
    (hy : Good y) (pay : ∀ p, eval (fun e => s e p) y ≤ w p) :
    eval d y ≤ B := by
  have h := eval_mono hy hx.2.2
  rw [eval_swap] at h
  exact Std.le_trans h (Std.le_trans (eval_mono hx.1 pay) hx.2.1)

/-- Equal-priced feasible measures and packings certify an exact optimum. -/
theorem certificate {s : E → P → R} {d : E → R} {w : P → R}
    {x : Mix R P} {y : Mix R E} {T : R} (hx : Cover s d w T x)
    (hy : Good y) (pay : ∀ p, eval (fun e => s e p) y ≤ w p)
    (val : eval d y = T) (B : R) :
    (∃ z, Cover s d w B z) ↔ T ≤ B := by
  constructor
  · rintro ⟨z,hz⟩
    rw [← val]
    exact packing_bound hz hy pay
  · intro h
    exact ⟨x,hx.1,Std.le_trans hx.2.1 h,hx.2.2⟩

section Pentagon
def edge (i j : Fin 5) := i == j || i == j + 1
def squareEdge (i j : Fin 5 × Fin 5) := edge i.1 j.1 && edge i.2 j.2
def five : List (Fin 5) := [0,1,2,3,4]
def pent : Mix Rat (Fin 5) := five.map fun p => (1/2,p)
def square : Mix Rat (Fin 5 × Fin 5) :=
  five.flatMap fun i => five.map fun j => (1/4,(i,j))

theorem uniform_good (ps : List P) (r : Rat) (hr : 0 ≤ r) :
    Good (ps.map fun p => (r,p)) := by
  intro u hu
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
  exact hr

theorem pentagon_fractional (B : Rat) :
    (∃ x, Cover (hit edge) (fun _ => 1) (fun _ => 1) B x) ↔ 5/2 ≤ B := by
  have g : Good pent := uniform_good five _ (by decide +kernel)
  apply certificate (x := pent) (y := pent) _ g _ _ B
  · exact ⟨g,by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem pentagon_square_fractional (B : Rat) :
    (∃ x, Cover (hit squareEdge) (fun _ => 1) (fun _ => 1) B x) ↔ 25/4 ≤ B := by
  have g : Good square := by
    intro u hu
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact (show (0 : Rat) ≤ 1/4 by decide +kernel)
  apply certificate (x := square) (y := square) _ g _ _ B
  · refine ⟨g,by decide +kernel,?_⟩
    rintro ⟨i,j⟩
    revert i j
    decide +kernel
  · rintro ⟨i,j⟩
    revert i j
    decide +kernel
  · decide +kernel
end Pentagon

/-- A product gate with three independent squarings and linear equations. -/
theorem integer_product_iff (a b c : Int) :
    c = a*b ↔ ∃ s u v w : Int, s = a+b ∧ u = a^2 ∧ v = b^2 ∧
      w = s^2 ∧ 2*c = w-u-v := by
  constructor
  · intro h
    exact ⟨a+b,a^2,b^2,(a+b)^2,rfl,rfl,rfl,rfl,by grind⟩
  · rintro ⟨s,u,v,w,rfl,rfl,rfl,rfl,h⟩
    apply Int.eq_of_mul_eq_mul_left (show (2 : Int) ≠ 0 by decide)
    grind

end ArchitectureOfWalls.Operational
