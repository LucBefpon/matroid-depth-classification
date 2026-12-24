/-
Bounded altered contraction-depth and attachment along nested prefixes.

A certificate takes steps at actual nonloops. A zero-rank scope needs no
steps, and disjoint rank-additive pieces share the same height budget.
A step is allowed before a split, so contraction of a path can be recorded
without naming the consecutive components met by the path.
-/
import Base
set_option autoImplicit false
namespace Depth
variable {α : Type} [Ground α]

inductive Ht : Mat α → S α → Int → Prop where
  | zero {M X} (r : M X = 0) : Ht M X 0
  | step {M X i h} (hi : i ∈ X) (r : M {i} = 1)
      (next : Ht (M ／ {i}) (X \ {i}) h) : Ht M X (h + 1)
  | split {M X Y h} (s : Summ M X Y)
      (left : Ht M Y h) (right : Ht M (X \ Y) h) : Ht M X h
  | mono {M X h k} (u : Ht M X h) (le : h ≤ k) : Ht M X k

namespace Ht
variable {M N : Mat α} {X Y Z T : S α} {i : α} {h k : Int}

theorem nonneg (u : Ht M X h) : 0 ≤ h := by
  induction u <;> omega

theorem empty (M : Mat α) (le : 0 ≤ h) : Ht M ∅ h := (zero M.zero).mono le

theorem eqOn (u : Ht M X h) (e : EqOn M N X) : Ht N X h := by
  induction u generalizing N with
  | @zero M X r => exact zero ((e (sub_refl _)).symm.trans r)
  | @step M X i h hi r _ ih =>
    exact step hi ((e (one_sub hi)).symm.trans r)
      (ih ((e.con (one_sub hi)).sub (sub_sd _ _)))
  | @split M X Y h s _ _ il ir =>
    have s' : Summ N X Y := by
      apply (summ_iff s.1).mpr
      rw [← e s.1, ← e (sub_sd X Y), ← e (sub_refl X), s.eq]
      exact Int.le_refl _
    exact split s' (il (e.sub s.1)) (ir (e.sub (sub_sd _ _)))
  | mono _ le ih => exact (ih e).mono le

/-- Contract a label, paying zero when it is a loop. -/
theorem step_rank (hi : i ∈ X) (u : Ht (M ／ {i}) (X \ {i}) h) :
    Ht M X (M {i} + h) := by
  by_cases r : M {i} = 1
  · rw [r, Int.add_comm]
    exact step hi r u
  have z : M {i} = 0 := by
    have a := M.card {i}
    rw [n_one] at a
    have := M.nonneg {i}
    omega
  have s : Summ M X {i} := by
    apply (summ_iff (one_sub hi)).mpr
    rw [z, Int.zero_add]
    exact M.mono (sub_sd _ _)
  rw [z, Int.zero_add]
  exact split s ((zero z).mono u.nonneg) (u.eqOn s.2.eqOn)

theorem single (M : Mat α) (i : α) : Ht M {i} 1 := by
  have u : Ht (M ／ {i}) ({i} \ {i}) 0 := by
    rw [show ({i} : S α) \ {i} = ∅ by sets]
    exact zero (Mat.zero _)
  have le := M.card {i}
  rw [n_one] at le
  exact (step_rank (X := {i}) (by simp) u).mono (by omega)

/-- Restrict a rank-additive partition to a smaller scope. -/
theorem summ_in (s : Summ M X Y) (a : Z ⊆ X) : Summ M Z (Z ∩ Y) :=
  ⟨by sets, s.2.sub (by sets) (by sets)⟩

theorem summ_sd (s : Summ M X Y) : Summ M X (X \ Y) := by
  refine ⟨sub_sd _ _, ?_⟩
  rw [show X \ (X \ Y) = Y by have := s.1; sets]
  exact s.2.symm

theorem summ_trans (s : Summ M X Y) (t : Summ M Y Z) : Summ M X Z := by
  apply (summ_iff (sub_trans t.1 s.1)).mpr
  have le := M.subadd (Y \ Z) (X \ Y)
  rw [show (Y \ Z) ∪ (X \ Y) = X \ Z by have := s.1; have := t.1; sets] at le
  have := s.eq
  have := t.eq
  omega

/-- On a summand, only the contracted labels within it affect ranks. -/
theorem con_piece (s : Summ M X Y) (a : T ⊆ X) :
    EqOn (M ／ (T ∩ Y)) (M ／ T) Y := by
  have g := (s.2.symm.sub (show T \ Y ⊆ X \ Y by sets) (sub_refl _)).eqOn
  have p := g.con (show T ∩ Y ⊆ Y by sets)
  rw [con_con, show (T \ Y) ∪ (T ∩ Y) = T by sets] at p
  exact p.symm

theorem summ_con (s : Summ M X Y) (a : T ⊆ X) :
    Summ (M ／ T) (X \ T) (Y \ T) := by
  have ys := s.1
  apply (summ_iff (show Y \ T ⊆ X \ T by sets)).mpr
  have e := s.2.sub (show T ∩ Y ⊆ Y by sets) (show T ∩ (X \ Y) ⊆ X \ Y by sets)
  unfold Skew at e
  rw [show (T ∩ Y) ∪ (T ∩ (X \ Y)) = T by sets] at e
  rw [show (X \ T) \ (Y \ T) = (X \ Y) \ T by sets,
      ← con_piece s a (sub_sd _ _), ← con_piece (summ_sd s) a (sub_sd _ _)]
  rw [con_r, con_r, con_r, split_un' a,
      show (T ∩ Y) ∪ (Y \ T) = Y by sets,
      show (T ∩ (X \ Y)) ∪ ((X \ Y) \ T) = X \ Y by sets]
  have := s.eq
  omega

/-- Contracting any subset of the current scope cannot increase height.
At a step commute the contractions, skipping that step when its label
has already been contracted or has become a loop. -/
theorem con (u : Ht M X h) (a : T ⊆ X) : Ht (M ／ T) (X \ T) h := by
  induction u generalizing T with
  | @zero M X r =>
    apply zero
    have := (M ／ T).nonneg (X \ T)
    have := con_le M T (X \ T)
    have := M.mono (sub_sd X T)
    omega
  | @step M X i h hi r _ ih =>
    have next := ih (show T \ {i} ⊆ X \ {i} by sets)
    rw [con_con, show ({i} : S α) ∪ (T \ {i}) = T ∪ {i} by sets, ← con_con,
        show (X \ {i}) \ (T \ {i}) = (X \ T) \ {i} by sets] at next
    by_cases it : i ∈ T
    · rw [con_con, un_of_sub' (one_sub it), show (X \ T) \ {i} = X \ T by sets] at next
      exact next.mono (by omega)
    · have := con_le M T {i}
      exact (step_rank (show i ∈ X \ T by sets) next).mono (by omega)
  | @split M X Y h s _ _ il ir =>
    have l := il (show T ∩ Y ⊆ Y by sets)
    have q := ir (show T ∩ (X \ Y) ⊆ X \ Y by sets)
    rw [show Y \ (T ∩ Y) = Y \ T by sets] at l
    rw [show (X \ Y) \ (T ∩ (X \ Y)) = (X \ T) \ (Y \ T) by sets] at q
    exact split (summ_con s a)
      (l.eqOn ((con_piece s a).sub (sub_sd _ _)))
      (q.eqOn ((con_piece (summ_sd s) a).sub (by sets)))
  | mono _ le ih => exact (ih a).mono le

/-- Restrictions to direct summands inherit the height bound. -/
theorem summ (u : Ht M X h) (s : Summ M X Y) : Ht M Y h := by
  have v := u.con (sub_sd X Y)
  rw [show X \ (X \ Y) = Y by have := s.1; sets] at v
  exact v.eqOn s.2.symm.eqOn

/-- Any contracted set can be prepended at cost at most its rank. -/
theorem «prefix» {M : Mat α} {X T : S α} (a : T ⊆ X) (u : Ht (M ／ T) (X \ T) h) :
    Ht M X (M T + h) := by
  by_cases e : T = ∅
  · subst T
    rw [M.zero, Int.zero_add]
    simpa using u
  obtain ⟨i, hi⟩ := nonempty.mp e
  have s : T \ {i} ⊆ X \ {i} := by sets
  have v : Ht (M ／ {i} ／ (T \ {i})) ((X \ {i}) \ (T \ {i})) h := by
    rw [con_con, split_un' (one_sub hi), show (X \ {i}) \ (T \ {i}) = X \ T by sets]
    exact u
  have w := step_rank (a hi) («prefix» s v)
  rw [con_r, split_un' (one_sub hi)] at w
  exact w.mono (by omega)
termination_by (n T).toNat
decreasing_by have := n_erase hi; have := n_pos e; omega

theorem rank (M : Mat α) (X : S α) : Ht M X (M X) := by
  have u : Ht (M ／ X) (X \ X) 0 := by
    rw [show X \ X = ∅ by sets]
    exact zero (Mat.zero _)
  simpa using («prefix» (sub_refl X) u)

/-- Glue component bounds. The inequality on h covers the empty scope. -/
theorem of_comps {X : S α} (h0 : 0 ≤ h) (u : ∀ Y, Comp M X Y → Ht M Y h) :
    Ht M X h := by
  by_cases e : X = ∅
  · subst X
    exact empty M h0
  by_cases g : ∃ Y, Summ M X Y ∧ Y ≠ ∅ ∧ Y ≠ X
  · obtain ⟨Y, s, ne, lt⟩ := g
    apply split s
    · exact of_comps h0 fun Z c => u Z ⟨summ_trans s c.1, c.2⟩
    · exact of_comps h0 fun Z c => u Z ⟨summ_trans (summ_sd s) c.1, c.2⟩
  · have c : Conn M X :=
      ⟨e, fun Y s ne => Classical.byContradiction fun lt => g ⟨Y, s, ne, lt⟩⟩
    have s : Summ M X X := by
      apply (summ_iff (sub_refl _)).mpr
      rw [show X \ X = ∅ by sets, M.zero, Int.add_zero]
      exact Int.le_refl _
    exact u X ⟨s, c⟩
termination_by (n X).toNat
decreasing_by
  · have := n_lt s.1 lt; have := n_nonneg Y; omega
  · have := n_sd s.1; have := n_pos ne; have := n_nonneg (X \ Y); omega

/-- Overlap is harmless when summands carrying the bound cover the scope. -/
theorem of_cover (h0 : 0 ≤ h)
    (u : ∀ i, i ∈ X → ∃ Y, i ∈ Y ∧ Summ M X Y ∧ Ht M Y h) : Ht M X h := by
  apply of_comps h0
  intro Z c
  obtain ⟨i, hi⟩ := nonempty.mp c.2.1
  obtain ⟨Y, yi, s, v⟩ := u i (c.1.1 hi)
  have e := c.2.2 (summ_in s c.1.1) (nonempty_of (mem_in.mpr ⟨hi, yi⟩))
  have d := summ_in c.1 s.1
  rw [show Y ∩ Z = Z by sets] at d
  exact v.summ d

/-- Equality on the whole set between two nested contractions forces
agreement on every subset of that set. -/
theorem eqOn_of_rank (s : X ⊆ T) (e : (M ／ X) Y = (M ／ T) Y) :
    EqOn (M ／ X) (M ／ T) Y := by
  have b : M ／ X ／ T = M ／ T := by rw [con_con, un_of_sub s]
  have g : Skew (M ／ X) T Y := skew_iff.mpr (by rw [b, e])
  have a := g.eqOn.symm
  rw [b] at a
  exact a

/-- An unchanged summand of a quotient is a summand before contraction. -/
theorem restore (d : Disj Y T) (s : Summ (M ／ T) Z Y) (e : M Y = (M ／ T) Y) :
    Summ M (T ∪ Z) Y := by
  have ys := s.1
  apply (summ_iff (show Y ⊆ T ∪ Z by sets)).mpr
  have g := s.eq
  rw [← e, con_r, con_r] at g
  rw [show (T ∪ Z) \ Y = T ∪ (Z \ Y) by sets]
  omega

/-- The residue consists of the unused path labels and the summands Z
still to be attached. Each witness may use any prefix extending q. -/
private theorem assemble_aux (M : Mat α) (T : S α) (p : Int → S α)
    (ord : ∀ a b, a ≤ b → p a ⊆ p b) (sub : ∀ a, p a ⊆ T) (cost : M T ≤ h)
    {q Z : S α} (qt : q ⊆ T) (d : Disj Z T)
    (cover : ∀ i, i ∈ Z → ∃ a Y, i ∈ Y ∧ q ⊆ p a ∧ Summ (M ／ T) Z Y ∧
      (M ／ p a) Y = (M ／ T) Y ∧ Ht (M ／ T) Y (h - M (p a))) :
    Ht (M ／ q) ((T \ q) ∪ Z) (h - M q) := by
  by_cases z : Z = ∅
  · rw [z, un_empty]
    apply (rank _ _).mono
    rw [con_r, split_un' qt]
    omega
  -- Choose a shortest eligible prefix. The indices themselves need not
  -- have a least value, but cardinalities are nonnegative integers.
  let P := fun a => ∃ Y, Y ≠ ∅ ∧ q ⊆ p a ∧ Summ (M ／ T) Z Y ∧
    (M ／ p a) Y = (M ／ T) Y ∧ Ht (M ／ T) Y (h - M (p a))
  obtain ⟨i, hi⟩ := nonempty.mp z
  obtain ⟨a₀, Y₀, h₀, s₀, g₀⟩ := cover i hi
  obtain ⟨a, ⟨Y, ne, qa, s, e, u⟩, least⟩ :=
    minimize P (fun b => n (p b)) 0 (fun b _ => n_nonneg _) a₀
      ⟨Y₀, nonempty_of h₀, s₀, g₀⟩
  have ys := s.1
  have at' := sub a
  have ac : M ／ p a ／ (T \ p a) = M ／ T := by rw [con_con, split_un' at']
  have sc : Summ (M ／ p a) ((T \ p a) ∪ Z) Y :=
    restore (d.shrink ys (sub_sd _ _)) (by rw [ac]; exact s) (by rw [ac]; exact e)
  -- Remove only this summand. For any overlapping witness, the difference
  -- is again a summand and inherits the same height and rank equality.
  have next : ∀ j, j ∈ Z \ Y → ∃ b V, j ∈ V ∧ p a ⊆ p b ∧
      Summ (M ／ T) (Z \ Y) V ∧ (M ／ p b) V = (M ／ T) V ∧
      Ht (M ／ T) V (h - M (p b)) := by
    intro j hj
    obtain ⟨b, V, jv, qb, sv, ev, uv⟩ := cover j hj.1
    have vs := sv.1
    have ab : p a ⊆ p b := by
      by_cases le : a ≤ b
      · exact ord a b le
      · have ge := least b ⟨V, nonempty_of jv, qb, sv, ev, uv⟩
        rw [eq_of_card (ord b a (by omega)) ge]
        exact sub_refl _
    refine ⟨b, V \ Y, ⟨jv, hj.2⟩, ab, ?_, eqOn_of_rank (sub b) ev (sub_sd _ _), ?_⟩
    · have g := summ_in sv (sub_sd Z Y)
      rw [show (Z \ Y) ∩ V = V \ Y by sets] at g
      exact g
    · have g := summ_sd (summ_in s vs)
      rw [show V \ (V ∩ Y) = V \ Y by sets] at g
      exact uv.summ g
  have rest := assemble_aux M T p ord sub cost at' (d.shrink (sub_sd Z Y) (sub_refl _)) next
  have v : Ht (M ／ p a) ((T \ p a) ∪ Z) (h - M (p a)) := by
    apply split sc (u.eqOn (eqOn_of_rank at' e).symm)
    rw [show ((T \ p a) ∪ Z) \ Y = (T \ p a) ∪ (Z \ Y) by sets]
    exact rest
  -- Contract the newly required labels before this split.
  have b : p a \ q ⊆ (T \ q) ∪ Z := by sets
  have w : Ht (M ／ q ／ (p a \ q)) (((T \ q) ∪ Z) \ (p a \ q)) (h - M (p a)) := by
    rw [con_con, split_un' qa, show ((T \ q) ∪ Z) \ (p a \ q) = (T \ p a) ∪ Z by sets]
    exact v
  apply («prefix» b w).mono
  rw [con_r, split_un' qa]
  omega
termination_by (n Z).toNat
decreasing_by have := n_sd ys; have := n_pos ne; have := n_nonneg (Z \ Y); omega

/-- Prefix attachment, charging only the rank of the path up to each
branch. A dependent prefix consumes no extra rounds for its loops. -/
theorem assemble_rank (s : T ⊆ X) (p : Int → S α)
    (ord : ∀ a b, a ≤ b → p a ⊆ p b) (sub : ∀ a, p a ⊆ T) (cost : M T ≤ h)
    (cover : ∀ i, i ∈ X \ T → ∃ a Y, i ∈ Y ∧
      Summ (M ／ T) (X \ T) Y ∧ (M ／ p a) Y = (M ／ T) Y ∧
      Ht (M ／ T) Y (h - M (p a))) : Ht M X h := by
  have u := assemble_aux M T p ord sub cost (empty_sub T) (sd_disj X T) (by
    intro i hi
    obtain ⟨a, Y, yi, g⟩ := cover i hi
    exact ⟨a, Y, yi, empty_sub _, g⟩)
  rwa [con_nil, sd_empty, split_un' s, M.zero, Int.sub_zero] at u

/-- Attach each summand once its ranks agree with the final contraction.
The labelled path need not be independent. Neither the prefixes nor the
sets witnessing the cover have to be distinct. -/
theorem assemble (s : T ⊆ X) (p : Int → S α)
    (ord : ∀ a b, a ≤ b → p a ⊆ p b) (sub : ∀ a, p a ⊆ T) (cost : n T ≤ h)
    (cover : ∀ i, i ∈ X \ T → ∃ a, n (p a) ≤ h ∧ ∃ Y, i ∈ Y ∧
      Summ (M ／ T) (X \ T) Y ∧ (M ／ p a) Y = (M ／ T) Y ∧
      Ht (M ／ T) Y (h - n (p a))) : Ht M X h := by
  apply assemble_rank s p ord sub (Int.le_trans (M.card _) cost)
  intro i hi
  obtain ⟨a, _, Y, yi, sm, e, u⟩ := cover i hi
  exact ⟨a, Y, yi, sm, e, u.mono (by have := M.card (p a); omega)⟩

/- The certificates satisfy exactly the altered contraction-depth recursion.
These converse implications rule out improvements from vacuous splits
or from taking a step before separating components. -/

theorem minimum (M : Mat α) (X : S α) :
    ∃ h, Ht M X h ∧ ∀ k, Ht M X k → h ≤ k :=
  minimize (Ht M X) id 0 (fun _ u => u.nonneg) (M X) (rank M X)

theorem components_iff : Ht M X h ↔ 0 ≤ h ∧ ∀ Y, Comp M X Y → Ht M Y h :=
  ⟨fun u => ⟨u.nonneg, fun _ c => u.summ c.1⟩, fun p => of_comps p.1 p.2⟩

theorem rank_zero_of_le (u : Ht M X h) (le : h ≤ 0) : M X = 0 := by
  induction u with
  | zero r => exact r
  | step _ _ next _ => have := next.nonneg; omega
  | split s _ _ il ir =>
    rw [← s.eq, il le, ir le, Int.add_zero]
  | mono _ hk ih => exact ih (Int.le_trans hk le)

theorem zero_iff : Ht M X 0 ↔ M X = 0 :=
  ⟨fun u => u.rank_zero_of_le (Int.le_refl _), zero⟩

theorem single_iff : Ht M {i} h ↔ M {i} ≤ h := by
  refine ⟨fun u => ?_, fun le => (rank M _).mono le⟩
  by_cases le : h ≤ 0
  · rw [u.rank_zero_of_le le]
    exact u.nonneg
  have := M.card {i}
  rw [n_one] at this
  omega

theorem connected_iff (c : Conn M X) (pos : 0 < M X) :
    Ht M X h ↔ ∃ i, i ∈ X ∧ Ht (M ／ {i}) (X \ {i}) (h - 1) := by
  constructor
  · intro u
    induction u with
    | zero r => omega
    | step hi _ next _ => exact ⟨_, hi, by simpa using next⟩
    | @split M X Y h s _ _ il ir =>
      by_cases e : Y = ∅
      · subst Y
        rw [sd_empty] at ir
        exact ir c pos
      · have eq := c.2 s e
        subst Y
        exact il c pos
    | mono _ le ih =>
      obtain ⟨i, hi, next⟩ := ih c pos
      exact ⟨i, hi, next.mono (by omega)⟩
  · rintro ⟨i, hi, next⟩
    have := M.card {i}
    rw [n_one] at this
    exact (step_rank hi next).mono (by omega)

end Ht
end Depth
