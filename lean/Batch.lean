/-
Combine ordered rounds. The retained set is chosen before the
survivor height or tree. Any subset of the omitted indices is safe.
-/
import Restore
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {C : α → S α} {r H : Nat} {L : S α}

def Ready (M : Mat α) (B I : S α) (C : α → S α) (L : S α) (r : Nat) (i : α) :=
  ∃ X J h, X ⊆ I ∧ J ⊆ X ∧ J ⊆ L ∧ J ≠ ∅ ∧ i ∈ X \ J ∧
    Robust (excess M B C) I X J r ∧
    HasTree (M ／ B) (C i) h ∧ ∀ j, j ∈ J → ∀ z, HasTree (M ／ B) (C j) z → h ≤ z

theorem Ready.mono (a : Ready M B I C L r i) (s : L ⊆ U) :
    Ready M B I C U r i := by
  obtain ⟨X,J,h,x,y,j,q⟩ := a
  exact ⟨X,J,h,x,y,sub_trans j s,q⟩

/-- No condition on how the survivor tree was obtained. -/
theorem Parts.restore (fam : Parts M E B I C)
    (ready : ∀ i, i ∈ I \ L → Ready M B I C L r i)
    (rounds : t < (r : Int)) {Y : S α} (omits : Y ⊆ I \ L) :
    Lifts M (E \ joined C Y) E t := by
  by_cases ne : Y = ∅
  · have eq : joined C Y = ∅ := by
      apply s_ext.mpr; intro x; simp [mem_join,ne]
    rw [eq,sd_empty]; exact Lifts.id _ _ _
  obtain ⟨i,m⟩ := Depth.nonempty.mp ne
  have v := sub_trans omits (sub_sd I L)
  obtain ⟨X,J,h,a,b,subJ,nonempty,omitted,robust,ht⟩ := ready i (omits m)
  have base : B ⊆ E \ joined C Y := by have := fam.scope v; have := fam.base; sets
  have sub : E \ joined C Y ⊆ E \ C i :=
    fun _ q => ⟨q.1,fun w => q.2 ⟨i,m,w⟩⟩
  have inc : ∀ j, j ∈ J → C j ⊆ E \ joined C Y := by
    intro j p x hx
    refine ⟨((fam.comp j (a (b p))).1.1 hx).1,?_⟩
    intro z
    obtain ⟨k,kY,kx⟩ := mem_join.mp z
    exact fam.dis j (a (b p)) k (v kY)
      (fun e => (omits kY).2 (subJ (e ▸ p))) hx kx
  have next := fam.restore_one a b robust rounds nonempty omitted base sub inc ht
  have eq : (E \ joined C Y) ∪ C i = E \ joined C (Y \ {i}) := by
    have avoid := fam.avoids (sub_trans (sub_sd Y {i}) v) (v m)
      (show i ∉ Y \ {i} by sets)
    have s := (fam.comp i (v m)).1.1
    have id := join_insert C (Y \ {i}) i
    rw [split_one m] at id
    rw [id]
    sets
  rw [eq] at next
  exact next.trans (Parts.restore fam ready rounds (sub_trans (sub_sd Y {i}) omits))
termination_by (n Y).toNat
decreasing_by have := n_erase m; have := n_nonneg (Y \ {i}); omega

def keepBudget (H : Nat) := 1 + ((H+1 : Nat) : Int) * binarySize H

theorem keep_nonneg (H : Nat) : 0 ≤ keepBudget H := by
  unfold keepBudget
  exact Int.add_nonneg (by decide) (Int.mul_nonneg (by omega) (binary_nn H))

/-- The witnesses need only be at least as tall as the omitted component.
One additional maximum-score component handles the case of zero excess. -/
theorem Parts.select (fam : Parts M E B I C) (tr : HasTree M E H)
    (bound : excess M B C I ≤ (H : Int)) :
    ∃ L, L ⊆ I ∧ n L ≤ keepBudget H ∧
      ∀ i, i ∈ I \ L → Ready M B I C L (H+1) i := by
  by_cases e : I = ∅
  · exact ⟨∅,empty_sub _,by rw [n_zero]; exact keep_nonneg H,
      fun _ m => False.elim (nonempty_of m.1 e)⟩
  obtain ⟨x,hx⟩ := nonempty.mp e
  have aux : ∀ i, ∃ h, i ∈ I → Exact (M ／ B) (C i) h ∧ 0 ≤ h ∧ h ≤ (H : Int) := by
    intro i
    by_cases m : i ∈ I
    · obtain ⟨h,b⟩ := ((tr.contract fam.base).restrict (fam.comp i m).1.1).minimum
      exact ⟨h,fun _ => b⟩
    · exact ⟨0,fun z => False.elim (m z)⟩
  let score := fun i => Classical.choose (aux i)
  have prop : ∀ i, i ∈ I → Exact (M ／ B) (C i) (score i) ∧ 0 ≤ score i ∧ score i ≤ (H : Int) :=
    fun i => Classical.choose_spec (aux i)
  obtain ⟨p,pm,hi⟩ := maximize I score (H : Int) (fun i m => (prop i m).2.2) x hx
  change p ∈ I at pm
  obtain ⟨U,u,b,r⟩ := layers fam.weight (sub_refl I) H (H+1) bound
    (score := score) (fun i m => (prop i m).2.1)
  let L := U ∪ {p}
  have li : L ⊆ I := un_sub u (one_sub pm)
  refine ⟨L,li,?_,?_⟩
  · have := n_un U {p}
    rw [n_one] at this
    unfold L keepBudget
    omega
  intro i m
  let J := tall score i L
  have sub : J ⊆ L := fun _ q => q.1
  have x : J ∪ {i} ⊆ I := un_sub (sub_trans sub li) (one_sub m.1)
  have z : p ∈ J := ⟨Or.inr rfl,hi i m.1⟩
  refine ⟨J ∪ {i},J,score i,x,sub_left _ _,sub,nonempty_of z,
    ⟨Or.inr rfl,fun q => m.2 (sub q)⟩,?_,(prop i m.1).1.1,?_⟩
  · intro j q P Q a c out
    have eq : j = i := by sets
    subst j
    have q' := r i ⟨m.1,fun g => m.2 (Or.inl g)⟩ P Q a c out
    apply Int.le_trans q' (n_mono _)
    exact fun _ w => ⟨⟨Or.inl w.1.1,w.1.2⟩,w.2⟩
  · intro j q k t
    exact Int.le_trans q.2 ((prop j (li (sub q))).1.2 k t)

theorem Parts.batch (fam : Parts M E B I C) (tr : HasTree M E H)
    (bound : excess M B C I ≤ (H : Int)) :
    ∃ L, L ⊆ I ∧ n L ≤ keepBudget H ∧
      ∀ Y, Y ⊆ I \ L → ∀ t, t ≤ (H : Int) →
        Lifts M (E \ joined C Y) E t := by
  obtain ⟨L,s,b,r⟩ := fam.select tr bound
  exact ⟨L,s,b,fun _ x _ y => fam.restore r (by omega) x⟩

/-- Deleting any element lowers the actual optimum. -/
def Critical (M : Mat α) (E : S α) (H : Nat) :=
  Exact M E H ∧ ∀ X, X ⊆ E → X ≠ E → ∃ t, t < (H : Int) ∧ HasTree M X t

theorem Critical.few (crit : Critical M E H) (fam : Parts M E B I C)
    (bound : excess M B C I ≤ (H : Int)) :
    n I ≤ keepBudget H := by
  obtain ⟨L,s,b,undo⟩ := fam.batch crit.1.1 bound
  by_cases a : I ⊆ L
  · exact Int.le_trans (n_mono a) b
  obtain ⟨i,p,q⟩ := not_sub a
  have u : ({i} : S α) ⊆ I \ L := one_sub ⟨p,q⟩
  have ne : E \ joined C {i} ≠ E := by
    obtain ⟨x,m⟩ := nonempty.mp (fam.comp i p).2.1
    have y : x ∈ E := ((fam.comp i p).1.1 m).1
    have z : x ∈ joined C {i} := ⟨i,rfl,m⟩
    sets
  obtain ⟨t,w,h⟩ := crit.2 _ (sub_sd _ _) ne
  have := crit.1.2 _ ((undo _ u _ (Int.le_of_lt w)).height h)
  omega

end Depth.Oracle
