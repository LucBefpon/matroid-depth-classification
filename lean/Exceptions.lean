/-
A connected summand crossing a branch, or meeting a branch too deep
for its own height, must consume a row on the path to that branch.
-/
import Splitting
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

theorem confined (l : Lam R F) (a : w ∈ R) (u : P ⊆ R)
    (pr : Valid N C P F) (cc : Conn N C) (hit : Hit C (F w))
    (no : Disj P (above R F (F w))) :
    C ⊆ F w := by
  have dis : Disj (paths P F (C ∩ F w)) (paths P F (C \ F w)) := by
    intro i hi gi
    have b : i ∈ P := hi.1
    obtain ⟨x,⟨_,xw⟩,xi⟩ := mem_paths.mp hi |>.2
    obtain ⟨y,⟨_,yw⟩,yi⟩ := mem_paths.mp gi |>.2
    rcases l (u b) a ⟨x,xi,xw⟩ with s|s
    · exact yw (s yi)
    · exact no b ⟨u b,s⟩
  have sp : Summ N C (C ∩ F w) := by
    apply (summ_iff (by sets)).mpr
    rw [show C \ (C ∩ F w) = C \ F w by sets]
    have b1 := pr.cover (show C ∩ F w ⊆ C by sets)
    have b2 := pr.cover (sub_sd C (F w))
    have b3 := n_mono (show paths P F (C ∩ F w) ∪ paths P F (C \ F w) ⊆ P by scopes)
    rw [dis.add,pr.size] at b3
    omega
  have eq := cc.2 sp (by sets)
  exact fun _ m => (show _ ∈ C ∩ F w by rwa [eq]).2

def Exact (M : Mat α) (E : S α) (h : Int) :=
  HasTree M E h ∧ ∀ t, HasTree M E t → h ≤ t

theorem HasTree.minimum (tr : HasTree M E t) :
    ∃ h, Exact M E h ∧ 0 ≤ h ∧ h ≤ t := by
  obtain ⟨h,q,min⟩ := minimize (HasTree M E) id 0 (fun _ s => s.nonneg) t tr
  exact ⟨h,⟨q,min⟩,q.nonneg,min t tr⟩

theorem fits_below (sh : Short E R F t) (sub : C ⊆ E) (fit : C ⊆ X)
    (u : P ⊆ R) (pr : Valid N C P F) (ne : C ≠ ∅)
    (no : Disj P (above R F X)) :
    HasTree N C (t - n (above R F X)) := by
  have depth : ∀ x, x ∈ C → n (above P F {x}) ≤ t - n (above R F X) := by
    intro x m
    have dj := no.shrink (show above P F {x} ⊆ P from fun _ z => z.1) (sub_refl _)
    have inc : above P F {x} ∪ above R F X ⊆ above R F {x} := by scopes
    have g := n_mono inc
    rw [dj.add] at g
    have s := sh.2 (sub m)
    omega
  obtain ⟨x,m⟩ := nonempty.mp ne
  exact ⟨P,F,pr,⟨Int.le_trans (n_nonneg _) (depth x m), fun _ => depth _⟩⟩

/-- A partial list of connected summands, with distinct representatives.
The list need not exhaust the components of M/B. -/
structure Parts (M : Mat α) (E B I : S α) (C : α → S α) : Prop where
  base : B ⊆ E
  comp : ∀ i, i ∈ I → Comp (M ／ B) (E \ B) (C i)
  dis : ∀ i, i ∈ I → ∀ j, j ∈ I → i ≠ j → Disj (C i) (C j)

variable {C : α → S α}

theorem Parts.sub (fam : Parts M E B I C) (a : J ⊆ I) : Parts M E B J C :=
  ⟨fam.base,fun i m => fam.comp i (a m),fun i m j u => fam.dis i (a m) j (a u)⟩

theorem Parts.count_rows (fam : Parts M E B I C)
    {J D P : S α} (a : J ⊆ I) (base : B ⊆ D) (s : D ⊆ E)
    (inc : ∀ i, i ∈ J → C i ⊆ D)
    (u : P ⊆ R) (va : Valid M D P F)
    (charge : ∀ i, i ∈ J → ∀ U, U ⊆ R → Valid (M ／ B) (C i) U F → Hit U T) :
    n J ≤ n (P ∩ T) := by
  by_cases ne : J = ∅
  · rw [ne,n_zero]; exact n_nonneg _
  obtain ⟨i,m⟩ := nonempty.mp ne
  have c := (fam.comp i (a m)).1
  obtain ⟨Q,g,v1,v2⟩ := va.privatePart base s (inc i m) c
  have b' : B ⊆ D \ C i := by have := c.1; sets
  have s' := sub_trans (sub_sd D (C i)) s
  have inc' : ∀ j, j ∈ J \ {i} → C j ⊆ D \ C i := by
    intro j h x hx
    exact ⟨inc j h.1 hx,fun z => fam.dis j (a h.1) i (a m) h.2 hx z⟩
  have recu := Parts.count_rows fam (sub_trans (sub_sd J {i}) a) b' s' inc'
    (sub_trans g u) v1 (fun j h => charge j h.1)
  obtain ⟨v,hv,tv⟩ := charge i m _ (sub_trans (sub_sd P Q) u) v2
  have dec := n_lt (show Q ∩ T ⊆ P ∩ T by sets)
    (show Q ∩ T ≠ P ∩ T by sets)
  rw [n_erase m] at recu
  omega
termination_by (n J).toNat
decreasing_by have := n_erase m; have := n_nonneg (J \ {i}); omega

theorem Parts.too_deep (fam : Parts M E B I C)
    (a : J ⊆ I) (base : B ⊆ D) (s : D ⊆ E)
    (inc : ∀ i, i ∈ J → C i ⊆ D)
    (va : Valid M D R F) (sh : Short D R F t) (row : w ∈ R)
    (ht : ∀ i, i ∈ J → ∀ z, HasTree (M ／ B) (C i) z → h ≤ z)
    (too : t - n (above R F (F w)) < h)
    (hit : ∀ i, i ∈ J → Hit (C i) (F w)) :
    n J ≤ t := by
  have p := fam.count_rows (T := above R F (F w)) a base s inc (sub_refl _) va
  have charge : ∀ i, i ∈ J → ∀ U, U ⊆ R → Valid (M ／ B) (C i) U F →
      Hit U (above R F (F w)) := by
    intro i m V u pr
    apply Classical.byContradiction
    intro no
    have dj : Disj V (above R F (F w)) := fun _ v q => no ⟨_,v,q⟩
    have conn := (fam.comp i (a m)).2
    have fit := confined va.lam row u pr conn (hit i m) dj
    have q := fits_below sh (inc i m) fit u pr conn.1 dj
    have := ht i m _ q
    omega
  obtain ⟨x,m,hx⟩ := va.share.edge_hits row
  exact Int.le_trans (p charge) (Int.le_trans (n_mono (show
    R ∩ above R F (F w) ⊆ above R F {x} by scopes)) (sh.2 m))

theorem Parts.crossing (fam : Parts M E B I C)
    (a : J ⊆ I) (base : B ⊆ D) (s : D ⊆ E)
    (inc : ∀ i, i ∈ J → C i ⊆ D)
    (va : Valid M D R F) (sh : Short D R F t) (row : w ∈ R)
    (hit : ∀ i, i ∈ J → Hit (C i) (F w))
    (out : ∀ i, i ∈ J → ¬ C i ⊆ F w) :
    n J ≤ t := by
  have p := fam.count_rows (T := above R F (F w)) a base s inc (sub_refl _) va
  have charge : ∀ i, i ∈ J → ∀ U, U ⊆ R → Valid (M ／ B) (C i) U F →
      Hit U (above R F (F w)) := by
    intro i m V u pr
    apply Classical.byContradiction
    intro no
    have dj : Disj V (above R F (F w)) := fun _ v q => no ⟨_,v,q⟩
    exact out i m (confined va.lam row u pr (fam.comp i (a m)).2 (hit i m) dj)
  obtain ⟨x,m,hx⟩ := va.share.edge_hits row
  exact Int.le_trans (p charge) (Int.le_trans (n_mono (show
    R ∩ above R F (F w) ⊆ above R F {x} by scopes)) (sh.2 m))

end Depth.Oracle
