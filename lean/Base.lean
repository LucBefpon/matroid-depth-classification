/-
Finite labelled sets and elementary cardinality facts.
Only the order, atom size and modular identity for cardinality are assumed.
All scopes use the same ground type. A contracted label remains a loop
until it is removed from the scope.
-/
import Std
set_option autoImplicit false
namespace Depth

abbrev S (α : Type) := α → Prop
variable {α : Type}

instance : Membership α (S α) := ⟨fun x i => x i⟩
instance : EmptyCollection (S α) := ⟨fun _ => False⟩
instance : Singleton α (S α) := ⟨fun i j => j = i⟩
instance : Union (S α) := ⟨fun x y i => x i ∨ y i⟩
instance : Inter (S α) := ⟨fun x y i => x i ∧ y i⟩
instance : SDiff (S α) := ⟨fun x y i => x i ∧ ¬y i⟩
instance : HasSubset (S α) := ⟨fun x y => ∀ ⦃i⦄, i ∈ x → i ∈ y⟩

def Disj (x y : S α) := ∀ ⦃i⦄, i ∈ x → i ∈ y → False
def Hit (x y : S α) := ∃ i, i ∈ x ∧ i ∈ y
def AllSet : S α := fun _ => True

variable {i j : α} {x y z t : S α}

@[simp, grind =] theorem mem_un : i ∈ x ∪ y ↔ i ∈ x ∨ i ∈ y := Iff.rfl
@[simp, grind =] theorem mem_in : i ∈ x ∩ y ↔ i ∈ x ∧ i ∈ y := Iff.rfl
@[simp, grind =] theorem mem_sd : i ∈ x \ y ↔ i ∈ x ∧ i ∉ y := Iff.rfl
@[simp, grind =] theorem mem_one : i ∈ ({j} : S α) ↔ i = j := Iff.rfl
@[simp] theorem mem_nil : i ∉ (∅ : S α) := fun h => h
@[simp] theorem mem_all : i ∈ (AllSet : S α) := True.intro
theorem sub_iff : x ⊆ y ↔ (∀ i, i ∈ x → i ∈ y) := Iff.rfl
theorem s_ext : x = y ↔ ∀ i, i ∈ x ↔ i ∈ y := by
  constructor
  · intro e i; rw [e]
  · intro h; funext i; exact propext (h i)
theorem dj_iff : Disj x y ↔ ∀ i, i ∈ x → i ∈ y → False := Iff.rfl
theorem hit_iff : Hit x y ↔ ∃ i, i ∈ x ∧ i ∈ y := Iff.rfl
theorem nonempty : x ≠ ∅ ↔ ∃ i, i ∈ x := by
  rw [Ne, s_ext]
  simp

macro "sets" : tactic => `(tactic|
  (simp only [Ne, s_ext, sub_iff, dj_iff, hit_iff, mem_un, mem_in,
    mem_sd, mem_one, mem_nil, mem_all] at * <;> grind only))

theorem sub_refl (x : S α) : x ⊆ x := fun _ h => h
theorem sub_trans (h : x ⊆ y) (g : y ⊆ z) : x ⊆ z := fun _ a => g (h a)
theorem sub_anti (h : x ⊆ y) (g : y ⊆ x) : x = y := by sets
theorem empty_sub (x : S α) : ∅ ⊆ x := fun _ h => False.elim h
theorem sub_all (x : S α) : x ⊆ AllSet := fun _ _ => True.intro
theorem nonempty_of (hi : i ∈ x) : x ≠ ∅ := nonempty.mpr ⟨i, hi⟩
theorem not_sub (h : ¬ x ⊆ y) : ∃ i, i ∈ x ∧ i ∉ y := by sets
theorem sub_left (x y : S α) : x ⊆ x ∪ y := fun _ h => Or.inl h
theorem sub_right (x y : S α) : y ⊆ x ∪ y := fun _ h => Or.inr h
theorem sub_sd (x y : S α) : x \ y ⊆ x := fun _ h => h.1
theorem un_sub (h : x ⊆ z) (g : y ⊆ z) : x ∪ y ⊆ z := by sets
theorem un_comm (x y : S α) : x ∪ y = y ∪ x := by sets
theorem un_assoc (x y z : S α) : (x ∪ y) ∪ z = x ∪ (y ∪ z) := by sets
theorem un_of_sub (h : x ⊆ y) : x ∪ y = y := by sets
theorem un_of_sub' (h : x ⊆ y) : y ∪ x = y := by sets
@[simp] theorem un_empty (x : S α) : x ∪ ∅ = x := by sets
@[simp] theorem empty_un (x : S α) : ∅ ∪ x = x := by sets
@[simp] theorem sd_empty (x : S α) : x \ ∅ = x := by sets
@[simp] theorem empty_sd (x : S α) : ∅ \ x = ∅ := by sets
theorem Disj.sym (h : Disj x y) : Disj y x := fun _ hy hx => h hx hy
theorem Disj.shrink (h : Disj x y) (a : z ⊆ x) (b : t ⊆ y) : Disj z t := by sets
theorem Disj.inter (h : Disj x y) : x ∩ y = ∅ := by sets
theorem Disj.sdiff (h : Disj x y) : x \ y = x := by sets
theorem Disj.not_hit (h : Disj x y) : ¬Hit x y := by sets
theorem sd_disj (x y : S α) : Disj (x \ y) y := by sets
theorem split_un (h : y ⊆ x) : (x \ y) ∪ y = x := by sets
theorem split_un' (h : y ⊆ x) : y ∪ (x \ y) = x := by sets
theorem split_one (h : i ∈ x) : (x \ {i}) ∪ {i} = x := by sets
theorem one_sub (h : i ∈ x) : ({i} : S α) ⊆ x := by sets


class Ground (α : Type) where
  n : S α → Int
  zero : n ∅ = 0
  one : ∀ i : α, n {i} = 1
  mono : ∀ {x y}, x ⊆ y → n x ≤ n y
  add : ∀ x y, n (x ∪ y) + n (x ∩ y) = n x + n y

variable [Ground α]
export Ground (n)

@[simp] theorem n_zero : n (∅ : S α) = 0 := Ground.zero
@[simp] theorem n_one (i : α) : n ({i} : S α) = 1 := Ground.one i
theorem n_mono (h : x ⊆ y) : n x ≤ n y := Ground.mono h
theorem n_add (x y : S α) : n (x ∪ y) + n (x ∩ y) = n x + n y := Ground.add x y
theorem n_nonneg (x : S α) : 0 ≤ n x := by
  have := n_mono (empty_sub x)
  rwa [n_zero] at this
theorem n_pos (h : x ≠ ∅) : 0 < n x := by
  obtain ⟨i, hi⟩ := nonempty.mp h
  have p := n_mono (one_sub hi)
  rw [n_one] at p
  omega
theorem n_un (x y : S α) : n (x ∪ y) ≤ n x + n y := by
  have := n_nonneg (x ∩ y)
  have := n_add x y
  omega
theorem Disj.add (h : Disj x y) : n (x ∪ y) = n x + n y := by
  have e := n_add x y
  rwa [h.inter, n_zero, Int.add_zero] at e
theorem n_sd (h : y ⊆ x) : n (x \ y) = n x - n y := by
  have p := (sd_disj x y).add
  rw [split_un h] at p
  omega
theorem n_erase (h : i ∈ x) : n (x \ {i}) = n x - 1 := by
  rw [n_sd (one_sub h), n_one]
theorem n_lt (h : x ⊆ y) (ne : x ≠ y) : n x < n y := by
  have e : y \ x ≠ ∅ := by sets
  have p := n_pos e
  rw [n_sd h] at p
  omega
theorem eq_of_card (h : x ⊆ y) (le : n y ≤ n x) : x = y := by
  apply Classical.byContradiction
  intro ne
  have := n_lt h ne
  omega

-- Order extrema with integer values on arbitrary nonempty predicates.
theorem minimize {β : Type} (P : β → Prop) (v : β → Int)
    (L : Int) (bd : ∀ i, P i → L ≤ v i) (x : β) (hx : P x) :
    ∃ t, P t ∧ ∀ i, P i → v t ≤ v i := by
  by_cases h : ∃ i, P i ∧ v i < v x
  · obtain ⟨i, hi, hl⟩ := h
    exact minimize P v L bd i hi
  · exact ⟨x, hx, fun i hi => Int.le_of_not_gt (fun lt => h ⟨i, hi, lt⟩)⟩
termination_by (v x - L).toNat
decreasing_by have := bd i hi; omega

theorem maximize {β : Type} (P : β → Prop) (v : β → Int)
    (U : Int) (bd : ∀ i, P i → v i ≤ U) (x : β) (hx : P x) :
    ∃ t, P t ∧ ∀ i, P i → v i ≤ v t := by
  obtain ⟨t, ht, ht'⟩ := minimize P (fun i => -v i) (-U)
    (fun i hi => Int.neg_le_neg (bd i hi)) x hx
  exact ⟨t, ht, fun i hi => by have h := ht' i hi; omega⟩

theorem small_set (P : S α → Prop) (x : S α) (hx : P x) :
    ∃ t, P t ∧ ∀ y, y ⊆ t → P y → y = t := by
  obtain ⟨t, ht, least⟩ := minimize P n 0 (fun s _ => n_nonneg s) x hx
  exact ⟨t, ht, fun y s p => eq_of_card s (least y p)⟩

theorem large_set (P : S α → Prop) (x : S α) (hx : P x) :
    ∃ t, P t ∧ ∀ y, P y → n y ≤ n t :=
  maximize P n (n AllSet) (fun s _ => n_mono (sub_all s)) x hx


structure Mat (α : Type) [Ground α] where
  r : S α → Int
  zero : r ∅ = 0
  mono : ∀ {x y}, x ⊆ y → r x ≤ r y
  card : ∀ x, r x ≤ n x
  sm : ∀ x y, r (x ∪ y) + r (x ∩ y) ≤ r x + r y

instance : CoeFun (Mat α) (fun _ => S α → Int) := ⟨Mat.r⟩
theorem mat_ext {M N : Mat α} (h : ∀ x, M x = N x) : M = N := by
  cases M; cases N; simp; exact funext h

namespace Mat
variable (M : Mat α)
theorem nonneg (x : S α) : 0 ≤ M x := by
  have h := M.mono (empty_sub x)
  rwa [M.zero] at h
theorem subadd (x y : S α) : M (x ∪ y) ≤ M x + M y := by
  have := M.sm x y
  have := M.nonneg (x ∩ y)
  omega
theorem growth (h : x ⊆ y) : M y - M x ≤ n y - n x := by
  have a := M.subadd x (y \ x)
  rw [split_un' h] at a
  have b := M.card (y \ x)
  rw [n_sd h] at b
  omega
theorem span_mono (h : x ⊆ y) (p : M (x ∪ t) = M x) :
    M (y ∪ t) = M y := by
  have a := M.sm (x ∪ t) y
  have b := M.mono (show y ∪ t ⊆ x ∪ t ∪ y by sets)
  have c := M.mono (show x ⊆ (x ∪ t) ∩ y by sets)
  have d := M.mono (sub_left y t)
  omega
def con (t : S α) : Mat α where
  r x := M (t ∪ x) - M t
  zero := by simp
  mono := by
    intro x y h
    have := M.mono (show t ∪ x ⊆ t ∪ y by sets)
    omega
  card := by
    intro x
    have := M.subadd t x
    have := M.card x
    omega
  sm := by
    intro x y
    have h := M.sm (t ∪ x) (t ∪ y)
    rw [show (t ∪ x) ∪ (t ∪ y) = t ∪ (x ∪ y) by sets,
        show (t ∪ x) ∩ (t ∪ y) = t ∪ (x ∩ y) by sets] at h
    omega
end Mat
infixl:72 " ／ " => Mat.con

variable {M N L : Mat α} {k : Int}
theorem con_r (M : Mat α) (x y : S α) : (M ／ x) y = M (x ∪ y) - M x := rfl
theorem con_con (M : Mat α) (x y : S α) : M ／ x ／ y = M ／ (x ∪ y) := by
  apply mat_ext
  intro t
  simp only [con_r, un_assoc]; omega
theorem con_comm (M : Mat α) (x y : S α) : M ／ x ／ y = M ／ y ／ x := by
  rw [con_con, con_con, un_comm x y]
@[simp] theorem con_nil (M : Mat α) : M ／ ∅ = M := by
  apply mat_ext
  intro t
  simp [con_r, M.zero]
theorem con_le (M : Mat α) (x y : S α) : (M ／ x) y ≤ M y := by
  rw [con_r]
  have := M.subadd x y
  omega
theorem con_anti (M : Mat α) (h : x ⊆ y) (z : S α) : (M ／ y) z ≤ (M ／ x) z := by
  have e := con_le (M ／ x) y z
  rwa [con_con, un_of_sub h] at e
theorem con_span (h : x ⊆ y) (p : M x = M y) : M ／ x = M ／ y := by
  apply mat_ext
  intro t
  have a := con_anti M h t
  have b := M.mono (show x ∪ t ⊆ y ∪ t by sets)
  simp only [con_r] at *
  omega

def EqOn (M N : Mat α) (x : S α) := ∀ ⦃y⦄, y ⊆ x → M y = N y
def Skew (M : Mat α) (x y : S α) := M (x ∪ y) = M x + M y
def Indep (M : Mat α) (x : S α) := M x = n x
def Circ (M : Mat α) (x : S α) :=
  M x + 1 = n x ∧ ∀ ⦃i⦄, i ∈ x → Indep M (x \ {i})
def Cap (M : Mat α) (x : S α) (k : Int) := ∀ ⦃q⦄, q ⊆ x → Circ M q → n q ≤ k
def Longest (M : Mat α) (x c : S α) := c ⊆ x ∧ Circ M c ∧ Cap M x (n c)
def Summ (M : Mat α) (x y : S α) := y ⊆ x ∧ Skew M y (x \ y)
def Conn (M : Mat α) (x : S α) :=
  x ≠ ∅ ∧ ∀ ⦃y⦄, Summ M x y → y ≠ ∅ → y = x
def Comp (M : Mat α) (x y : S α) := Summ M x y ∧ Conn M y
def Active (M : Mat α) (x d : S α) := ∃ q, q ⊆ x ∧ Circ (M ／ d) q ∧ Indep M q

-- Elementary structural algebra.
theorem EqOn.refl (M : Mat α) (x : S α) : EqOn M M x := fun _ _ => rfl
theorem EqOn.symm (h : EqOn M N x) : EqOn N M x := fun _ s => (h s).symm
theorem EqOn.trans (h : EqOn M N x) (g : EqOn N L x) :
    EqOn M L x := fun _ s => (h s).trans (g s)
theorem EqOn.sub (h : EqOn M N x) (s : y ⊆ x) : EqOn M N y :=
  fun _ t => h (sub_trans t s)
theorem EqOn.con (h : EqOn M N x) (s : y ⊆ x) : EqOn (M ／ y) (N ／ y) x := by
  intro z t
  rw [con_r, con_r, h (un_sub s t), h s]
theorem Skew.symm (h : Skew M x y) : Skew M y x := by
  unfold Skew at *
  rw [un_comm, h, Int.add_comm]
theorem skew_iff : Skew M x y ↔ (M ／ x) y = M y := by
  unfold Skew
  rw [con_r]; omega
theorem Skew.sub (h : Skew M x y) (a : z ⊆ x) (b : t ⊆ y) : Skew M z t := by
  have g : Skew M z y := by
    have := con_anti M a y
    have := con_le M z y
    rw [skew_iff] at *
    omega
  have p := g.symm
  have := con_anti M b z
  have := con_le M t z
  rw [skew_iff] at p
  apply Skew.symm
  rw [skew_iff]
  omega
theorem Skew.eqOn (h : Skew M x y) : EqOn (M ／ x) M y :=
  fun _ s => skew_iff.mp (h.sub (sub_refl _) s)
theorem Summ.eq (h : Summ M x y) : M y + M (x \ y) = M x := by
  have p := h.2
  unfold Skew at p
  rw [split_un' h.1] at p
  exact p.symm
theorem summ_iff (h : y ⊆ x) : Summ M x y ↔ M y + M (x \ y) ≤ M x := by
  have p := M.subadd y (x \ y)
  rw [split_un' h] at p
  refine ⟨fun s => Int.le_of_eq s.eq, fun g => ⟨h, ?_⟩⟩
  unfold Skew
  rw [split_un' h]
  omega
theorem Indep.sub (h : Indep M x) (s : y ⊆ x) : Indep M y := by
  have := M.growth s
  have := M.card y
  unfold Indep at *
  omega
theorem Indep.of_con (h : Indep (M ／ x) y) : Indep M y := by
  have := con_le M x y
  have := M.card y
  unfold Indep at *
  omega

end Depth
