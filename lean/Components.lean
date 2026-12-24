/-
Components on a fixed scope. Summands are rank-additive pieces and
components are the nonempty connected summands. Their identification
by circuits uses only the rank axioms and existence of bases.
-/
import Height
import Basic
set_option autoImplicit false

namespace Depth
variable {α : Type} [Ground α]
variable {M : Mat α} {i : α} {X Y Z y : S α}

namespace Components

theorem summ_self (M : Mat α) (X : S α) : Summ M X X := by
  apply (summ_iff (sub_refl X)).mpr
  rw [show X \ X = ∅ by sets, M.zero, Int.add_zero]
  exact Int.le_refl _

/-- A connected restriction meeting a summand lies entirely inside it. -/
theorem inside (c : Conn M Y) (s : Y ⊆ X) (d : Summ M X Z) (h : Hit Y Z) : Y ⊆ Z := by
  have ne : Y ∩ Z ≠ ∅ := nonempty.mpr h
  have e := c.2 (Ht.summ_in d s) ne
  exact fun _ hi => (show _ ∈ Y ∩ Z by rw [e]; exact hi).2

/-- If no circuit crosses the partition, bases of its sides have
independent union and hence the partition is rank-additive. -/
theorem summ_of_circuits (s : Y ⊆ X)
    (closed : ∀ q, q ⊆ X → Circ M q → Hit Y q → q ⊆ Y) : Summ M X Y := by
  obtain ⟨B, b⟩ := basis M Y
  obtain ⟨C, c⟩ := basis M (X \ Y)
  have by' := b.1
  have cy := c.1
  have incl : B ∪ C ⊆ X := by sets
  have dj : Disj B C := by sets
  have independent : Indep M (B ∪ C) := by
    apply Classical.byContradiction
    intro dep
    obtain ⟨q, sub, circ⟩ := exists_circ dep
    by_cases hit : Hit Y q
    · have qy := closed q (sub_trans sub incl) circ hit
      exact circ.dep (b.2.1.sub (by sets))
    · exact circ.dep (c.2.1.sub (by sets))
  apply (summ_iff s).mpr
  have le := M.mono incl
  unfold Indep at independent
  rw [independent, dj.add, b.size, c.size] at le
  exact le

end Components

theorem exists_comp (M : Mat α) (a : i ∈ X) : ∃ Y, i ∈ Y ∧ Comp M X Y := by
  obtain ⟨Y, ⟨hi, s⟩, least⟩ := small_set (fun Y => i ∈ Y ∧ Summ M X Y)
    X ⟨a, Components.summ_self M X⟩
  refine ⟨Y, hi, s, nonempty_of hi, ?_⟩
  intro Z t ne
  by_cases h : i ∈ Z
  · exact least Z t.1 ⟨h, Ht.summ_trans s t⟩
  · have eq := least (Y \ Z) (sub_sd _ _) ⟨⟨hi, h⟩, Ht.summ_trans s (Ht.summ_sd t)⟩
    obtain ⟨j, hj⟩ := nonempty.mp ne
    have no : j ∈ Y \ Z := by rw [eq]; exact t.1 hj
    exact False.elim (no.2 hj)

theorem Comp.inside (c : Comp M X Y) (d : Summ M X Z) (h : Hit Y Z) : Y ⊆ Z :=
  Components.inside c.2 c.1.1 d h

theorem Comp.eq_of_hit (c : Comp M X Y) (d : Comp M X Z) (h : Hit Y Z) : Y = Z :=
  sub_anti (c.inside d.1 h) (d.inside c.1 (by sets))

theorem Comp.disj (c : Comp M X Y) (d : Comp M X Z) (ne : Y ≠ Z) : Disj Y Z :=
  fun i yi zi => ne (c.eq_of_hit d ⟨i, yi, zi⟩)

theorem Comp.skew (c : Comp M X Y) (d : Comp M X Z) (ne : Y ≠ Z) : Skew M Y Z :=
  c.1.2.sub (sub_refl _) (fun _ zi => ⟨d.1.1 zi, fun yi => c.disj d ne yi zi⟩)

theorem exists_comp_of_conn (c : Conn M Y) (s : Y ⊆ X) :
    ∃ Z, Y ⊆ Z ∧ Comp M X Z := by
  obtain ⟨i, hi⟩ := nonempty.mp c.1
  obtain ⟨Z, zi, d⟩ := exists_comp M (s hi)
  exact ⟨Z, Components.inside c s d.1 ⟨i, hi, zi⟩, d⟩

theorem Circ.conn (c : Circ M X) : Conn M X := by
  refine ⟨c.ne, ?_⟩
  intro Y s ne
  apply Classical.byContradiction
  intro proper
  have left := c.proper s.1 proper
  have right := c.proper (sub_sd X Y) (by have := s.1; sets)
  have e := s.eq
  unfold Indep at left right
  rw [left, right, n_sd s.1] at e
  have := c.1
  omega

theorem Conn.active (c : Conn M X) (s : y ⊆ X) (ne : y ≠ ∅)
    (d : Comp (M ／ y) (X \ y) Z) : Active M Z y := by
  apply Classical.byContradiction
  intro a
  have dj := (sd_disj X y).shrink d.1.1 (sub_refl _)
  have g := Ht.restore dj d.1 ((no_active a) (sub_refl _)).symm
  rw [split_un' s] at g
  have e := c.2 g d.2.1
  obtain ⟨i, hi⟩ := nonempty.mp ne
  exact dj (by rw [e]; exact s hi) hi

theorem Conn.single_of_indep (c : Conn M X) (a : Indep M X) : ∃ i, X = {i} := by
  obtain ⟨i, hi⟩ := nonempty.mp c.1
  have s : Summ M X {i} := by
    apply (summ_iff (one_sub hi)).mpr
    have := M.card {i}
    have t := M.card (X \ {i})
    rw [n_erase hi] at t
    rw [n_one] at this
    unfold Indep at a
    omega
  exact ⟨i, (c.2 s (nonempty_of (mem_one.mpr rfl))).symm⟩

end Depth
