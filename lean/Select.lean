/-
An abstract covering lemma. A flat is a set strictly increasing the
weight whenever any new element is inserted. We need only the
single-element strict increase and its inheritance by subsets.
-/
import Base
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {f : S α → Int}

def Flat (f : S α → Int) (I P : S α) :=
  P ⊆ I ∧ ∀ i, i ∈ I → i ∉ P → f P < f (P ∪ {i})

structure Weight (f : S α → Int) (I : S α) : Prop where
  nn : ∀ J, J ⊆ I → 0 ≤ f J
  mono : ∀ X Y, X ⊆ Y → Y ⊆ I → f X ≤ f Y
  inc : ∀ X Y, X ⊆ Y → Y ⊆ I → ∀ i, i ∈ I → i ∉ Y →
    f Y < f (Y ∪ {i}) → f X < f (X ∪ {i})

theorem Weight.complete (m : Weight f I) (a : A ⊆ I)
    (u : f A < f (A ∪ {i})) :
    ∃ P, Flat f I P ∧ A ⊆ P ∧ i ∉ P := by
  obtain ⟨P,⟨ap,pi,eq⟩,best⟩ := large_set
    (fun P => A ⊆ P ∧ P ⊆ I ∧ f P = f A) A ⟨sub_refl _,a,rfl⟩
  refine ⟨P,⟨pi,?_⟩,ap,?_⟩
  · intro j hj miss
    have q : P ∪ {j} ⊆ I := by sets
    have r := m.mono _ _ (sub_left P {j}) q
    by_cases w : f P < f (P ∪ {j})
    · exact w
    · have b := best _ ⟨sub_trans ap (sub_left P {j}),q,by omega⟩
      have e := eq_of_card (sub_left P {j}) b
      exact False.elim (miss (e.symm ▸ (show j ∈ P ∪ {j} from Or.inr rfl)))
  · intro h
    have := m.mono _ _ (un_sub ap (one_sub h)) pi
    omega


/-- Every nonempty sublist has a last index separated from the rest. -/
def Essential (f : S α → Int) (I L : S α) : Prop :=
  ∀ X, X ⊆ L → X ≠ ∅ → ∃ i, i ∈ X ∧ ∃ P Q, Flat f I P ∧ Flat f I Q ∧
    X \ {i} ⊆ P ∪ Q ∧ i ∉ P ∪ Q

def binarySize : Nat → Int
  | 0 => 0
  | k+1 => 2 * binarySize k + 1

theorem binary_eq (k : Nat) : binarySize k = (2 : Int)^k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [binarySize,ih,Int.pow_succ]; omega

theorem binary_nn (k : Nat) : 0 ≤ binarySize k := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih => rw [binarySize]; omega

theorem essential_size (m : Weight f I) (u : Essential f I R) (s : R ⊆ I)
    (k : Nat) (a : X ⊆ R) (bound : f X ≤ (k : Int)) : n X ≤ binarySize k := by
  induction k generalizing X with
  | _ =>
    by_cases ne : X = ∅
    · rw [ne,n_zero]; exact binary_nn _
    obtain ⟨i,hi,P,Q,p,q,sub,no⟩ := u X a ne
    have less : ∀ W, Flat f I W → i ∉ W → f (X ∩ W) < f X := by
      intro W w h
      have e := m.inc (X ∩ W) W (by sets) w.1 i (s (a hi)) h (w.2 i (s (a hi)) h)
      have g := m.mono _ _ (show (X ∩ W) ∪ {i} ⊆ X by sets) (sub_trans a s)
      omega
    have l := less P p (by sets)
    have r := less Q q (by sets)
    have x0 := m.nn (X ∩ P) (by sets)
    first
    | omega
    | rename_i k ih
      have y := ih (X := X ∩ P) (by sets) (by omega)
      have z := ih (X := X ∩ Q) (by sets) (by omega)
      have v := n_mono (show X \ {i} ⊆ (X ∩ P) ∪ (X ∩ Q) by sets)
      have w := n_un (X ∩ P) (X ∩ Q)
      rw [n_erase hi] at v
      rw [binarySize]
      omega


variable {score : α → Int}

def Tests (f : S α → Int) (I X L : S α) (score : α → Int) : Prop :=
  ∀ i, i ∈ X → ∀ P Q, Flat f I P → Flat f I Q → i ∉ P ∪ Q →
    ∃ j, j ∈ L ∧ score i ≤ score j ∧ j ∉ P ∪ Q

/-- Recurse after removing a minimum-score index, then consider that
index last. Accept it precisely if two flats missing it can still cover
the preceding accepted list. -/
theorem greedy (I : S α) (f : S α → Int) {X : S α}
    (pos : ∀ i, i ∈ X → 0 ≤ score i) :
    ∃ L, L ⊆ X ∧ n L ≤ n X ∧ Essential f I L ∧ Tests f I X L score := by
  by_cases e : X = ∅
  · exact ⟨∅,empty_sub _,n_mono (empty_sub _),fun _ a b => False.elim (b (sub_anti a (empty_sub _))),
      fun _ m => False.elim (nonempty_of m e)⟩
  obtain ⟨x,hx⟩ := nonempty.mp e
  obtain ⟨i,m,low⟩ := minimize X score 0 pos x hx
  change i ∈ X at m
  obtain ⟨U,u,_,a,b⟩ := greedy I f (X := X \ {i}) (fun j h => pos j h.1)
  by_cases add : ∃ P Q, Flat f I P ∧ Flat f I Q ∧ U ⊆ P ∪ Q ∧ i ∉ P ∪ Q
  · obtain ⟨P,Q,p,q,c,no⟩ := add
    refine ⟨U ∪ {i},by sets,n_mono (by sets),?_,?_⟩
    · intro Y s ne
      by_cases w : i ∈ Y
      · exact ⟨i,w,P,Q,p,q,by sets,no⟩
      · exact a Y (by sets) ne
    · intro j v A B y z out
      by_cases w : j = i
      · subst j; exact ⟨i,Or.inr rfl,Int.le_refl _,out⟩
      obtain ⟨k,t,l,r⟩ := b j ⟨v,w⟩ A B y z out
      exact ⟨k,Or.inl t,l,r⟩
  · refine ⟨U,sub_trans u (sub_sd _ _),n_mono (by sets),a,?_⟩
    intro j v A B y z out
    by_cases w : j = i
    · subst j
      obtain ⟨k,t,l⟩ := not_sub (show ¬ U ⊆ A ∪ B from fun r => add ⟨A,B,y,z,r,out⟩)
      exact ⟨k,t,low k (u t).1,l⟩
    · exact b j ⟨v,w⟩ A B y z out
termination_by (n X).toNat
decreasing_by have := n_erase m; have := n_nonneg (X \ {i}); omega

def tall (score : α → Int) (i : α) (L : S α) : S α :=
  fun j => j ∈ L ∧ score i ≤ score j

omit [Ground α] in
theorem mem_tall : j ∈ tall score i I ↔ j ∈ I ∧ score i ≤ score j := Iff.rfl

def Robust (f : S α → Int) (I X L : S α) (r : Nat) :=
  ∀ i, i ∈ X \ L → ∀ P Q, Flat f I P → Flat f I Q → i ∉ P ∪ Q →
    (r : Int) ≤ n (L \ (P ∪ Q))

theorem layers (m : Weight f I) (s : X ⊆ I) (k r : Nat)
    (bound : f I ≤ (k : Int)) (pos : ∀ i, i ∈ X → 0 ≤ score i) :
    ∃ L, L ⊆ X ∧ n L ≤ (r : Int) * binarySize k ∧
      ∀ i, i ∈ X \ L → ∀ P Q, Flat f I P → Flat f I Q → i ∉ P ∪ Q →
        (r : Int) ≤ n (tall score i L \ (P ∪ Q)) := by
  induction r generalizing X with
  | zero =>
    exact ⟨∅,empty_sub _,by simp,fun _ _ _ _ _ _ _ => n_nonneg _⟩
  | succ r ih =>
    obtain ⟨U,a,_,g,b⟩ := greedy I f pos
    have u := sub_trans a s
    have size := essential_size m g u k (sub_refl U) (Int.le_trans
      (m.mono _ _ u (sub_refl _)) bound)
    obtain ⟨V,c,z,y⟩ := ih (sub_trans (sub_sd X U) s) (fun j w => pos j w.1)
    refine ⟨U ∪ V,by sets,?_,?_⟩
    · have := n_un U V
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
    · intro i h P Q p q no
      have d := y i (by sets) P Q p q no
      obtain ⟨j,jp,jl,jo⟩ := b i h.1 P Q p q no
      have inc : tall score i V \ (P ∪ Q) ⊆ tall score i (U ∪ V) \ (P ∪ Q) :=
        fun _ e => ⟨⟨Or.inr e.1.1,e.1.2⟩,e.2⟩
      have ne : tall score i V \ (P ∪ Q) ≠ tall score i (U ∪ V) \ (P ∪ Q) := by
        intro e
        have w : j ∈ tall score i (U ∪ V) \ (P ∪ Q) := ⟨⟨Or.inl jp,jl⟩,jo⟩
        rw [← e] at w
        exact (c w.1.1).2 jp
      have := n_lt inc ne
      omega

end Depth.Oracle
