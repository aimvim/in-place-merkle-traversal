import Std

/-! # In-place Merkle traversal

Checked with Lean 4.37.0 and its bundled standard library.
The main theorems are Paths.Machine.weighted_optimum, Paths.Machine.exact_pair,
Paths.Machine.strict_optimum, Paths.Flow.exact_streaming, Paths.Space.peak_curve
and Paths.Space.tight_time. For end-to-end results on flat arrays see
Paths.ArrayCode.free_merges, Paths.ArrayCode.pointwise_attained,
Paths.ArrayCode.pointwise_lower and Paths.ArrayCode.semantic_time.
For arbitrary workspaces and write-only output see Paths.ArrayCode.retention,
Paths.ArrayCode.weighted, Paths.ArrayCode.stream_exact and Paths.ArrayCode.stream_capped.
The final commands print the transitive axioms of the selected results. -/

set_option autoImplicit false

/-! ## Lower -/

/-! Unrestricted forward derivability, the resident cut and a streamed cut.
Addresses name nodes by (first leaf, height). A leaf log may contain repeats.
Even unaligned extra nodes are allowed in the relaxation used for the bound. -/

namespace Paths
structure Node where
  lo : Nat
  ht : Nat
deriving DecidableEq, Repr

def Node.stop (v : Node) : Nat := v.lo + 2 ^ v.ht
def Inside (v : Node) (x : Nat) : Prop := v.lo ≤ x ∧ x < v.stop

inductive Derives (start : Node → Prop) : Node → Prop
  | read {v} : start v → Derives start v
  | join {a j} : Derives start ⟨a, j⟩ → Derives start ⟨a + 2^j, j⟩ →
      Derives start ⟨a, j+1⟩

theorem trace_leaf {P : Node → Prop} {v : Node} (der : Derives P v)
    (x : Nat) (hx : Inside v x) :
    ∃ w, P w ∧ Inside w x ∧ v.lo ≤ w.lo ∧ w.stop ≤ v.stop := by
  induction der with
  | read h => exact ⟨_, h, hx, Nat.le_refl _, Nat.le_refl _⟩
  | @join a j _ _ ih₁ ih₂ =>
    simp only [Inside, Node.stop, Nat.two_pow_succ] at *
    by_cases ht : x < a + 2^j
    · obtain ⟨w, p, u, b, e⟩ := ih₁ ⟨hx.1, ht⟩
      exact ⟨w, p, u, b, by omega⟩
    · obtain ⟨w, p, u, b, e⟩ := ih₂ ⟨by omega, by omega⟩
      exact ⟨w, p, u, by omega, by omega⟩

def Supply (old : Node → Prop) (cache : List Node) (log : List Nat) (v : Node) : Prop :=
  old v ∨ v ∈ cache ∨ (v.ht = 0 ∧ v.lo ∈ log)

def Hit (c : List Node) (l r : Nat) : Prop :=
  ∃ w ∈ c, l ≤ w.lo ∧ w.lo < r

theorem segment {old : Node → Prop} {c : List Node} {y : List Nat} {l j : Nat}
    (d : Derives (Supply old c y) ⟨l,j⟩)
    (exc : ∀ v, old v → l ≤ v.lo → v.lo < l + 2^j → False) :
    Hit c l (l + 2^j) ∨ ∀ x, l ≤ x → x < l + 2^j → x ∈ y := by
  by_cases hit : Hit c l (l + 2^j)
  · exact .inl hit
  right
  intro x h₁ h₂
  obtain ⟨w, use, hw, lo, _⟩ := trace_leaf d x ⟨h₁,h₂⟩
  have lt := Nat.lt_of_le_of_lt hw.1 h₂
  rcases use with pre | cached | ⟨leaf,mem⟩
  · exact False.elim (exc w pre lo lt)
  · exact False.elim (hit ⟨w,cached,lo,lt⟩)
  · simp only [Inside, Node.stop, leaf, Nat.pow_zero] at hw
    rwa [show x = w.lo by omega]

theorem log_length {y : List Nat} {l n : Nat}
    (all : ∀ x, l ≤ x → x < l+n → x ∈ y) : n ≤ y.length := by
  have hs : List.range' l n ⊆ y := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hx
    apply all <;> omega
  simpa using (List.nodup_range' (s := l) (n := n)).length_le_of_subset hs

theorem dyadic_cover {a x h : Nat} (lt : a < x) (ub : x < a + 2^h) :
    ∃ j < h, a + 2^j ≤ x ∧ x < a + 2^j + 2^j := by
  induction h with
  | zero => simp at ub; omega
  | succ h ih =>
    rw [Nat.two_pow_succ] at ub
    by_cases h' : x < a + 2^h
    · obtain ⟨j,hj,hx⟩ := ih h'
      exact ⟨j,by omega,hx⟩
    · exact ⟨h, Nat.lt_succ_self _, by omega, by omega⟩

-- Once the largest m intervals are charged, the pivot and all shorter
-- intervals require 2^k distinct leaves.
theorem resident_count {a k m : Nat} (apos : 0 < a)
    (c : List Node) (y : List Nat) (space : c.length ≤ m)
    (pivot : Hit c 0 a ∨ a-1 ∈ y)
    (sides : ∀ j < k+m, Hit c (a+2^j) (a+2^j+2^j) ∨
      ∀ x, a+2^j ≤ x → x < a+2^j+2^j → x ∈ y) :
    2^k ≤ y.length := by
  induction m generalizing c with
  | zero =>
    have ce : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst c
    simp [Hit] at pivot sides
    have hi : List.range' (a+1) (2^k-1) ⊆ y := by
      intro x hx
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp hx
      obtain ⟨j,hj,b,e⟩ := dyadic_cover (a := a) (x := x) (h := k) (by omega) (by omega)
      exact sides j hj x b e
    have ne : a-1 ∉ List.range' (a+1) (2^k-1) := by
      intro h
      obtain ⟨i,_,he⟩ := List.mem_range'.mp h
      omega
    have hn := List.nodup_cons.mpr ⟨ne,List.nodup_range' (s := a+1) (n := 2^k-1)⟩
    have bound := hn.length_le_of_subset (List.cons_subset.mpr ⟨pivot,hi⟩)
    simp only [List.length_cons, List.length_range'] at bound
    omega
  | succ m ih =>
    rcases sides (k+m) (by omega) with ⟨w,hw,hwlo,_⟩ | all
    · apply ih (c.erase w)
      · rw [List.length_erase_of_mem hw]; omega
      · rcases pivot with ⟨v,hv,b,e⟩ | leaf
        · have hne : v ≠ w := by intro eq; subst v; omega
          exact .inl ⟨v, (List.mem_erase_of_ne hne).mpr hv,b,e⟩
        · exact .inr leaf
      · intro j hj
        rcases sides j (by omega) with ⟨v,hv,b,e⟩ | all
        · have hei := Nat.pow_le_pow_right (n := 2) (by decide) (show j+1 ≤ k+m by omega)
          rw [Nat.two_pow_succ] at hei
          have hne : v ≠ w := by intro eq; subst v; omega
          exact .inl ⟨v, (List.mem_erase_of_ne hne).mpr hv,b,e⟩
        · exact .inr all
    · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k m)) (log_length all)

-- The old path at the final leaf of the left half. The new path is for
-- the first leaf of the right half. The boundary is a = 2^r.
def west (r : Nat) (v : Node) : Prop :=
  v = ⟨2^r,r⟩ ∨ (v.ht < r ∧ v.lo + 2^(v.ht+1) = 2^r)

def east (r : Nat) (v : Node) : Prop :=
  v = ⟨0,r⟩ ∨ (v.ht < r ∧ v.lo = 2^r + 2^v.ht)

theorem resident_lower (k m : Nat) (c : List Node) (y : List Nat)
    (space : c.length ≤ m)
    (makes : ∀ v, east (k+m) v → Derives (Supply (west (k+m)) c y) v) :
    2^k ≤ y.length := by
  let r := k+m
  have ha := Nat.two_pow_pos r
  apply resident_count (a := 2^r) ha c y space
  · have d := makes ⟨0,r⟩ (.inl rfl)
    obtain ⟨w,use,hw,_,_⟩ := trace_leaf d (2^r-1) (by simp [Inside,Node.stop]; omega)
    simp only [Inside, Node.stop] at hw
    rcases use with (h | ⟨_,h⟩) | hc | ⟨leaf,mem⟩
    · change w = ⟨2^r,r⟩ at h
      subst w; simp at hw; omega
    · change w.lo + 2^(w.ht+1) = 2^r at h
      rw [Nat.two_pow_succ] at h
      have hp := Nat.two_pow_pos w.ht
      omega
    · exact .inl ⟨w,hc,Nat.zero_le _,by omega⟩
    · right
      rw [leaf, Nat.pow_zero] at hw
      rwa [show 2^r - 1 = w.lo by omega]
  · intro j hj
    apply segment (makes ⟨2^r+2^j,j⟩ (.inr ⟨hj,rfl⟩))
    rintro v (h | ⟨_,h⟩) lo _
    · change v = ⟨2^r,r⟩ at h
      subst v; have hp := Nat.two_pow_pos j; simp at lo; omega
    · change v.lo + 2^(v.ht+1) = 2^r at h
      have hp := Nat.two_pow_pos j
      have hp' := Nat.two_pow_pos v.ht
      omega
end Paths

/-! ## Stream -/

namespace Paths

/-! A window may stream values in any order. Only the cache at the start
of the window is charged. No restriction on internal storage is needed. -/

def LH (a j : Nat) := a - 2^(j+1)
def RH (a j : Nat) := a + 2^j

theorem both_sides_count {a b n : Nat} (fit : 2^(b+n) ≤ a)
    (c : List Node)
    (left : ∀ j, b ≤ j → j < b+n → Hit c (LH a j) (LH a j + 2^j))
    (right : ∀ j, b ≤ j → j < b+n → Hit c (RH a j) (RH a j + 2^j)) :
    2*n ≤ c.length := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,hu,ul,ur⟩ := left (b+n) (by omega) (by omega)
    obtain ⟨v,hv,vl,vr⟩ := right (b+n) (by omega) (by omega)
    have fu : 2^(b+n+1) ≤ a := fit
    unfold LH RH at *
    rw [Nat.two_pow_succ] at fu ul ur
    have pos := Nat.two_pow_pos (b+n)
    have nv : v ≠ u := by intro e; subst v; omega
    have vh := (List.mem_erase_of_ne nv).mpr hv
    have saved : ∀ w : Node, w ∈ c → u.lo < w.lo → w.lo < v.lo →
        w ∈ (c.erase u).erase v := by
      intro w hw hu' hv'
      have n₁ : w ≠ u := by intro e; subst w; omega
      have n₂ : w ≠ v := by intro e; subst w; omega
      exact (List.mem_erase_of_ne n₂).mpr ((List.mem_erase_of_ne n₁).mpr hw)
    have step : 2*n ≤ ((c.erase u).erase v).length := by
      apply ih (by omega)
      · intro j hj he
        obtain ⟨w,hw,l,r⟩ := left j hj (by omega)
        have le := Nat.pow_le_pow_right (n := 2) (by decide) (show j+1 ≤ b+n by omega)
        have p := Nat.two_pow_pos j
        rw [Nat.two_pow_succ] at le l r
        exact ⟨w,saved w hw (by omega) (by omega),by rw [Nat.two_pow_succ]; exact l,
          by rw [Nat.two_pow_succ]; exact r⟩
      · intro j hj he
        obtain ⟨w,hw,l,r⟩ := right j hj (by omega)
        have le := Nat.pow_le_pow_right (n := 2) (by decide) (show j+1 ≤ b+n by omega)
        rw [Nat.two_pow_succ] at le
        exact ⟨w,saved w hw (by omega) (by omega),l,r⟩
    have hl := List.length_pos_of_mem vh
    have hl' := List.length_pos_of_mem hu
    rw [List.length_erase_of_mem vh, List.length_erase_of_mem hu] at step
    rw [List.length_erase_of_mem hu] at hl
    omega

theorem streaming_lower (b n : Nat) (c : List Node) (y : List Nat)
    (small : y.length < 2^b)
    (makes : ∀ v, west (b+n) v ∨ east (b+n) v →
      Derives (Supply (fun _ => False) c y) v) :
    2*n ≤ c.length := by
  let a := 2^(b+n)
  have need : ∀ l j, b ≤ j → (west (b+n) ⟨l,j⟩ ∨ east (b+n) ⟨l,j⟩) →
      Hit c l (l+2^j) := by
    intro l j hj output
    rcases segment (makes _ output) (by simp) with hit | all
    · exact hit
    · have h := log_length all
      have le := Nat.pow_le_pow_right (n := 2) (by decide) hj
      omega
  apply both_sides_count (a := a) (b := b) (Nat.le_refl _) c
  · intro j hj jr
    apply need _ _ hj
    have bound : 2^(j+1) ≤ a := Nat.pow_le_pow_right (by decide) jr
    exact .inl (.inr ⟨jr, Nat.sub_add_cancel bound⟩)
  · intro j hj jr
    exact need _ _ hj (.inr (.inr ⟨jr,rfl⟩))

-- With just h+c slots a two-round window has an exponential cost.
theorem streaming_in_place (q c : Nat) (cache : List Node) (y : List Nat)
    (space : cache.length ≤ (2*q+c+3)+c)
    (makes : ∀ v, west (2*q+c+2) v ∨ east (2*q+c+2) v →
      Derives (Supply (fun _ => False) cache y) v) :
    2^q ≤ y.length := by
  by_cases small : y.length < 2^q
  · rw [show 2*q+c+2 = q+(q+c+2) by omega] at makes
    have b := streaming_lower q (q+c+2) cache y small makes
    omega
  · omega
end Paths

/-! ## Geometry -/

namespace Paths

-- Height j sibling of the leaf x. Addresses use absolute offsets.
def sib (x j : Nat) : Nat :=
  let u := x / 2^j
  if u % 2 = 0 then (u+1)*2^j else (u-1)*2^j

def path (H x : Nat) (v : Node) : Prop := v.ht < H ∧ v.lo = sib x v.ht

theorem pow_step (n : Nat) : 2^(n+1) = 2^n * 2 := Nat.pow_succ _ _

theorem twodiv {x j : Nat} (h : 2^(j+1) ∣ x) :
    2^j ∣ x ∧ x / 2^j % 2 = 0 := by
  rw [pow_step] at h
  obtain ⟨q,e⟩ := h
  rw [Nat.mul_assoc] at e
  exact ⟨⟨_,e⟩,by rw [e,Nat.mul_div_cancel_left _ (Nat.two_pow_pos j), Nat.mul_mod_right]⟩

theorem odddiv {x j : Nat} (h : 2^j ∣ x) (no : ¬2^(j+1) ∣ x) :
    x / 2^j % 2 = 1 := by
  have eq := Nat.mul_div_cancel' h
  rcases Nat.mod_two_eq_zero_or_one (x / 2^j) with e|e
  · apply False.elim
    apply no
    obtain ⟨r,hr⟩ := Nat.dvd_iff_mod_eq_zero.mpr e
    rw [hr,←Nat.mul_assoc,←pow_step] at eq
    exact ⟨r,eq.symm⟩
  · exact e

theorem stable {x j : Nat} (h : ¬2^j ∣ x+1) : sib (x+1) j = sib x j := by
  unfold sib; rw [Nat.succ_div,ite_eq_right h,Nat.add_zero]

theorem sib_right {x j : Nat} (h : 2^(j+1) ∣ x) :
    sib x j = x + 2^j := by
  obtain ⟨d,e⟩ := twodiv h
  simp only [sib,e,↓reduceIte,Nat.add_mul,Nat.one_mul,Nat.mul_comm (x / 2^j) (2^j),
    Nat.mul_div_cancel' d]

theorem sib_prev {x j : Nat} (h : 2^(j+1) ∣ x+1) :
    sib x j + 2^(j+1) = x+1 := by
  obtain ⟨d,e⟩ := twodiv h
  have r := Nat.mul_div_cancel' d
  rw [Nat.succ_div,ite_eq_left d] at r e
  have o : ¬x/2^j%2 = 0 := by omega
  have v : 0 < x / 2^j := Nat.pos_of_ne_zero (fun h => by simp [h] at e)
  let q := x / 2^j
  have a : (q-1)*2^j+2^j = q*2^j := by
    rw [← Nat.succ_mul, show (q-1).succ = q by omega]
  simp only [sib,ite_eq_right o,Nat.two_pow_succ,←Nat.add_assoc]
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (2^j)] at r
  exact (congrArg (· + 2^j) a).trans r

theorem sib_left {x j : Nat} (h : 2^j ∣ x) (no : ¬2^(j+1) ∣ x) :
    sib x j + 2^j = x := by
  have e := odddiv h no
  have v : 0 < x/2^j := Nat.pos_of_ne_zero (fun h => by simp [h] at e)
  simp [sib,e]
  rw [←Nat.succ_mul,show (x/2^j-1).succ = x/2^j by omega,Nat.mul_comm,Nat.mul_div_cancel' h]

theorem midpoint_old {r : Nat} {v : Node} (h : path (r+1) (2^r-1) v) : west r v := by
  obtain ⟨a,j⟩ := v
  change j < r+1 ∧ a = sib (2^r-1) j at h
  have hp := Nat.two_pow_pos r
  have e : 2^r-1+1 = 2^r := by omega
  by_cases top : j = r
  · subst j
    left
    have l : (2^r-1)/2^r = 0 := Nat.div_eq_of_lt (by omega)
    simp [h.2,sib,l]
  · right
    have w : 2^(j+1) ∣ 2^r-1+1 := by
      rw [e]; exact Nat.pow_dvd_pow 2 (by omega)
    exact ⟨by simpa using (show j < r by omega), by
      change a + 2^(j+1) = 2^r
      rw [h.2,sib_prev w,e]⟩

theorem midpoint_new {r : Nat} {v : Node} (h : east r v) : path (r+1) (2^r) v := by
  rcases h with rfl | ⟨low,e⟩
  · simp [path,sib,Nat.div_self (Nat.two_pow_pos r)]
  · exact ⟨by omega, e.trans (sib_right (x := 2^r) (Nat.pow_dvd_pow _ low)).symm⟩

theorem Derives.mono {P Q : Node → Prop} (f : ∀ v, P v → Q v)
    {v : Node} (d : Derives P v) : Derives Q v := by
  induction d with
  | read h => exact .read (f _ h)
  | join _ _ l r => exact .join l r

theorem from_leaves {P : Node → Prop} {a j : Nat}
    (cover : ∀ z, a ≤ z → z < a+2^j → P ⟨z,0⟩) : Derives P ⟨a,j⟩ := by
  induction j generalizing a with
  | zero => exact .read (cover a (by omega) (by simp))
  | succ j ih =>
    simp only [Nat.two_pow_succ] at cover
    exact .join (ih (by intro z l r; apply cover <;> omega))
      (ih (by intro z l r; apply cover <;> omega))

theorem fold_left {P : Node → Prop} {H x j : Nat}
    (old : ∀ v, path H x v → P v) (leaf : P ⟨x,0⟩)
    (lt : j ≤ H) (w : 2^j ∣ x+1) :
    Derives P ⟨x+1-2^j,j⟩ := by
  induction j with
  | zero => simpa using (Derives.read leaf)
  | succ j ih =>
    have s := sib_prev w
    have l := old ⟨sib x j,j⟩ ⟨by simpa using (show j < H by omega),rfl⟩
    rw [show sib x j = x+1-2^(j+1) by omega] at l
    have r := ih (by omega) (twodiv w).1
    rw [Nat.two_pow_succ] at s
    rw [show x+1-2^j = x+1-2^(j+1)+2^j by rw [Nat.two_pow_succ]; omega] at r
    exact .join (.read l) r

/-- One authentication step, parametrized by the source of each new right root. -/
theorem next_path {P : Node → Prop} {H x : Nat}
    (old : ∀ v, path H x v → P v) (leaf : P ⟨x,0⟩)
    (supply : ∀ j < H, 2^(j+1) ∣ x+1 → Derives P ⟨x+1+2^j,j⟩)
    (v : Node) (out : path H (x+1) v) : Derives P v := by
  obtain ⟨a,j⟩ := v
  change j < H ∧ a = sib (x+1) j at out
  rw [out.2]
  by_cases div : 2^j ∣ x+1
  · by_cases flip : 2^(j+1) ∣ x+1
    · rw [sib_right flip]; exact supply j out.1 flip
    · have e := sib_left div flip
      rw [show sib (x+1) j = x+1-2^j by omega]
      exact fold_left old leaf (by omega) div
  · rw [stable div]
    exact .read (old _ ⟨out.1,rfl⟩)

-- A new right root always fits when the requesting leaf fits.
theorem room {H n j : Nat} (inside : n < 2^H) (hj : j < H) (w : 2^(j+1) ∣ n) :
    n + 2^(j+1) ≤ 2^H := by
  have h := Nat.dvd_sub (Nat.pow_dvd_pow 2 hj) w
  have d := Nat.le_of_dvd (by omega : 0 < 2^H-n) h
  omega

end Paths

/-! ## Scheduler -/

/-! One unit of work is a completed subtree (a chunk). One block has m
ticks, one for each unit of processor capacity, not one for each job.
Lane i has period m·2^(i+1) ticks and needs 2^(i+1) units. -/
namespace Paths.Clock

def size (i : Nat) := 2^(i+1)
def period (m i : Nat) := m * size i
def quota (m i : Nat) := (m-i) * size i
def bypass (m i : Nat) := (m-i-1) * size i

-- Position in the input stream of lane i, since the start of its period.
def pos (m t : Nat) : Nat → Nat
  | 0 => t % period m 0
  | i+1 => min (pos m t i) (bypass m i) + (t / period m i % 2) * bypass m i

def progress (m t i : Nat) := pos m t i - bypass m i
def Reaches (m t i : Nat) : Prop := ∀ j < i, pos m t j < bypass m j
def Chosen (m t i : Nat) : Prop := Reaches m t i ∧ bypass m i ≤ pos m t i

theorem size_succ (i : Nat) : size (i+1) = size i * 2 := Nat.pow_succ _ _
theorem size_pos (i : Nat) : 0 < size i := Nat.two_pow_pos _
theorem period_succ (m i : Nat) : period m (i+1) = period m i * 2 := by
  simp [period, size_succ, Nat.mul_assoc]
theorem period_pos {m : Nat} (hm : 0 < m) (i : Nat) : 0 < period m i :=
  Nat.mul_pos hm (size_pos i)
theorem quota_succ (m i : Nat) : quota m (i+1) = bypass m i + bypass m i := by
  unfold quota bypass
  rw [size_succ, ← Nat.mul_assoc (m-(i+1)), Nat.sub_add_eq, Nat.mul_two]

theorem quota_eq {m i : Nat} (hi : i < m) :
    quota m i = bypass m i + size i := by
  unfold quota bypass
  conv => lhs; rw [show m-i = m-i-1+1 by omega, Nat.add_mul, Nat.one_mul]

theorem pos_le {m : Nat} (hm : 0 < m) (t i : Nat) : pos m t i ≤ quota m i := by
  cases i with
  | zero =>
    exact Nat.le_of_lt (Nat.mod_lt t (period_pos hm 0))
  | succ i =>
    rw [pos, quota_succ]
    rcases Nat.mod_two_eq_zero_or_one (t / period m i) with h | h <;>
      rw [h] <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega

theorem progress_le {m i : Nat} (hi : i < m) (t : Nat) : progress m t i ≤ size i := by
  have h := pos_le (m := m) (by omega) t i
  rw [quota_eq hi] at h
  unfold progress
  omega

theorem reaches_succ (m t i : Nat) :
    Reaches m t (i+1) ↔ Reaches m t i ∧ pos m t i < bypass m i := by
  unfold Reaches
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨h,a⟩ j hj
    by_cases hj' : j = i
    · subst j; exact a
    · exact h j (by omega)

theorem reach_or_selected (m t i : Nat) :
    Reaches m t i ∨ ∃ j < i, Chosen m t j := by
  induction i with
  | zero => exact .inl (fun j hj => by omega)
  | succ i ih =>
    rcases ih with h | ⟨j,hj,sel⟩
    · by_cases stop : bypass m i ≤ pos m t i
      · exact .inr ⟨i,by omega,h,stop⟩
      · exact .inl ((reaches_succ ..).mpr ⟨h,Nat.lt_of_not_le stop⟩)
    · exact .inr ⟨j,by omega,sel⟩

theorem chooses {m : Nat} (hm : 0 < m) (t : Nat) : ∃ i < m, Chosen m t i := by
  have h : bypass m (m-1) ≤ pos m t (m-1) := by
    simp [bypass, show m-(m-1)-1 = 0 by omega]
  rcases reach_or_selected m t m with r | sel
  · exact False.elim (Nat.not_le_of_lt (r (m-1) (by omega)) h)
  · exact sel

theorem unique {m t i j : Nat} (a : Chosen m t i) (b : Chosen m t j) : i = j := by
  rcases Nat.lt_trichotomy i j with l|e|l
  · exact False.elim (Nat.not_le_of_lt (b.1 i l) a.2)
  · exact e
  · exact False.elim (Nat.not_le_of_lt (a.1 j l) b.2)

-- A recurrence rather than classical choice gives executable 0/1 service.
def tick (m t : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => if pos m t i < bypass m i then tick m t i else 0

theorem tick_iff (m t i : Nat) : tick m t i = 1 ↔ Reaches m t i := by
  induction i with
  | zero => simp [tick,Reaches]
  | succ i ih =>
    rw [tick,reaches_succ]
    split <;> simp_all

theorem tick_cases (m t i : Nat) : tick m t i = 0 ∨ tick m t i = 1 := by
  induction i with
  | zero => exact .inr rfl
  | succ i ih => rw [tick]; split; exact ih; exact .inl rfl

def charge (m t i : Nat) := tick m t i - tick m t (i+1)

theorem charge_iff (m t i : Nat) : charge m t i = 1 ↔ Chosen m t i := by
  unfold charge Chosen
  simp only [tick]
  split
  · simp; omega
  · rw [Nat.sub_zero, tick_iff]; simp_all

theorem charge_cases (m t i : Nat) : charge m t i = 0 ∨ charge m t i = 1 := by
  have a := tick_cases m t i
  unfold charge
  omega

theorem spill (m t i : Nat) :
    min (pos m t i + tick m t i) (bypass m i) =
      min (pos m t i) (bypass m i) + tick m t (i+1) := by
  have a := tick_cases m t i
  simp only [tick]; split <;> omega

theorem increment (m t i : Nat) :
    progress m t i + charge m t i = pos m t i + tick m t i - bypass m i := by
  have a := tick_cases m t i
  unfold progress charge
  simp only [tick]; split <;> omega

theorem half_wrap {p t : Nat} (hp : 0 < p) (w : p ∣ t+1) :
    (p*2 ∣ t+1 ↔ t / p % 2 = 1) := by
  have e : (t+1)/p = t/p + 1 := by rw [Nat.succ_div,ite_eq_left w]
  have eq := Nat.mul_div_cancel' w
  constructor
  · rintro ⟨u,hu⟩
    rw [hu,Nat.mul_assoc,Nat.mul_div_cancel_left _ hp] at e
    omega
  · intro h
    refine ⟨(t/p)/2+1,?_⟩
    rw [Nat.mul_assoc, show 2*(t/p/2+1) = (t+1)/p by omega]
    exact eq.symm

/-- The input position either advances by its incoming service bit or
is reset at the end of the period with all capacity accounted for. -/
theorem roll {m : Nat} (hm : 0 < m) (t i : Nat) :
    (period m i ∣ t+1 →
      pos m (t+1) i = 0 ∧ pos m t i + tick m t i = quota m i) ∧
    (¬period m i ∣ t+1 →
      pos m (t+1) i = pos m t i + tick m t i) := by
  induction i with
  | zero =>
    have e := Nat.mod_add_div t (period m 0)
    have f := Nat.mod_add_div (t+1) (period m 0)
    have q : quota m 0 = period m 0 := rfl
    rw [Nat.succ_div] at f
    simp only [pos, tick, q]
    constructor
    · intro w
      have v := Nat.mod_eq_zero_of_dvd w
      rw [ite_eq_left w,Nat.mul_add,Nat.mul_one] at f
      exact ⟨v,by omega⟩
    · intro w
      rw [ite_eq_right w] at f
      simp only [Nat.add_zero] at f
      omega
  | succ i ih =>
    have pp := period_pos hm i
    have il := spill m t i
    have eq : quota m i ≥ bypass m i := Nat.mul_le_mul_right _ (by omega : m-i-1 ≤ m-i)
    rw [period_succ,quota_succ]
    simp only [pos,Nat.succ_div]
    by_cases w : period m i ∣ t+1
    · obtain ⟨zero,full⟩ := ih.1 w
      rw [ite_eq_left w,zero]
      rw [full, Nat.min_eq_right eq] at il
      have parity := half_wrap pp w
      constructor
      · intro big
        have b := parity.mp big
        rw [b,show (t / period m i + 1) % 2 = 0 by omega]
        simp only [Nat.zero_mul,Nat.one_mul, Nat.zero_min]
        exact ⟨trivial,by omega⟩
      · intro small
        have b : t / period m i % 2 = 0 := by omega
        rw [b,show (t / period m i + 1) % 2 = 1 by omega]
        simp only [Nat.zero_mul,Nat.one_mul,Nat.zero_min]
        omega
    · have nw : ¬ period m i * 2 ∣ t+1 := by
        intro hw
        exact w (Nat.dvd_trans (Nat.dvd_mul_right _ _) hw)
      rw [ite_eq_right w, ih.2 w,il]
      simp only [Nat.add_zero]
      exact ⟨fun pre => False.elim (nw pre),fun _ => by omega⟩

theorem period_step {m i : Nat} (hi : i < m) (t : Nat) :
    (period m i ∣ t+1 →
      progress m (t+1) i = 0 ∧ progress m t i + charge m t i = size i) ∧
    (¬period m i ∣ t+1 →
      progress m (t+1) i = progress m t i + charge m t i) := by
  have s := roll (m := m) (by omega) t i
  rw [increment]
  unfold progress
  constructor
  · intro w
    obtain ⟨z,e⟩ := s.1 w
    rw [z,e,quota_eq hi]
    omega
  · intro w
    rw [s.2 w]

theorem start_zero (m i : Nat) : progress m 0 i = 0 := by
  have h : pos m 0 i = 0 := by
    induction i <;> simp_all [pos]
  simp [progress,h]

theorem capacity {m i : Nat} (hi : i < m) (t : Nat) :
    progress m t i + charge m t i ≤ size i := by
  obtain ⟨w,nw⟩ := period_step hi t
  by_cases reset : period m i ∣ t+1
  · exact Nat.le_of_eq (w reset).2
  · rw [← nw reset]; exact progress_le hi _

end Paths.Clock

/-! ## Stack -/

/-! A binary carry stack with the completed root kept in the top slot.
The values and address-dependent compression function are arbitrary. -/
namespace Paths

structure Labels (α : Type) where
  val : Nat → Nat → α
  merge : Nat → Nat → α → α → α
  law : ∀ a h, merge a h (val a h) (val (a + 2^h) h) = val a (h+1)

abbrev Slots (α : Type) := Nat → α
def tail {α} (g : Slots α) : Slots α := fun i => g (i+1)
def put {α} (x : α) (g : Slots α) : Slots α
  | 0 => x
  | i+1 => g i

namespace Carry
variable {α : Type} (L : Labels α)

-- The next chunk is number p, of height b. The even chunk of its pair
-- has left endpoint 'pairBase'.
def pairBase (a b p : Nat) := a + (p/2)*2^(b+1)

def Ready (a b p : Nat) (g : Slots α) : Nat → Prop
  | 0 => (p = 1 → g 0 = L.val a b) ∧ (p = 2 → g 0 = L.val a (b+1))
  | i+1 => (p%2 = 1 → g 0 = L.val (pairBase a b p) b) ∧
      Ready a (b+1) (p/2) (tail g) i

def push (a b p : Nat) (g : Slots α) (x : α) : Nat → Slots α
  | 0 => put (if p%2 = 0 then x else L.merge a b (g 0) x) (tail g)
  | i+1 =>
      if p%2 = 0 then put x (tail g)
      else put (g 0) (push a (b+1) (p/2) (tail g)
        (L.merge (pairBase a b p) b (g 0) x) i)

theorem even_place {p : Nat} (e : p%2 = 0) (a b : Nat) :
    a + p * 2^b = pairBase a b (p+1) := by
  unfold pairBase
  rw [Nat.two_pow_succ, Nat.mul_add]
  rw [← Nat.add_mul, show (p+1)/2 + (p+1)/2 = p by omega]

theorem odd_place {p : Nat} (e : p%2 = 1) (a b : Nat) :
    a + p * 2^b = pairBase a b p + 2^b := by
  unfold pairBase
  rw [Nat.two_pow_succ,Nat.mul_add,← Nat.add_mul,Nat.add_assoc,
    ← Nat.succ_mul,show (p/2+p/2).succ = p by omega]

theorem empty (a b : Nat) (g : Slots α) (i : Nat) :
    Ready L a b 0 g i := by
  induction i generalizing b g <;> simp_all [Ready]

theorem full {a b : Nat} {g : Slots α} {i : Nat}
    (h : Ready L a b (Clock.size i) g i) :
    g i = L.val a (b+(i+1)) := by
  induction i generalizing b g with
  | zero => exact h.2 rfl
  | succ i ih =>
    rw [Ready,Clock.size_succ] at h
    have s := h.2
    rw [Nat.mul_div_cancel _ (by decide : 0 < 2)] at s
    have r := ih s
    rw [show b+(i+1+1) = b+1+(i+1) by omega]
    exact r

theorem advance {a b p i : Nat} {g : Slots α}
    (ok : Ready L a b p g i) (lt : p < Clock.size i) :
    Ready L a b (p+1) (push L a b p g (L.val (a+p*2^b) b) i) i := by
  induction i generalizing b p g with
  | zero =>
    change p < 2 at lt
    rw [Ready] at ok
    rcases (show p = 0 ∨ p = 1 by omega) with e|e
    · subst p; simp [Ready,push,put]
    · subst p; simp [Ready,push,put,ok.1 rfl,L.law]
  | succ i ih =>
    rw [Ready] at ok
    rw [Ready,push]
    rcases Nat.mod_two_eq_zero_or_one p with ev|odd
    · rw [ite_eq_left ev]
      refine ⟨fun _ => ?_,?_⟩
      · simp only [put,even_place ev]
      · rw [show (p+1)/2 = p/2 by omega]
        exact ok.2
    · rw [ite_eq_right (by omega : ¬p%2 = 0)]
      refine ⟨by omega,?_⟩
      rw [show (p+1)/2 = p/2+1 by omega]
      have hv : L.merge (pairBase a b p) b (g 0) (L.val (a+p*2^b) b) =
          L.val (a + p/2*2^(b+1)) (b+1) := by
        rw [ok.1 odd,odd_place odd,L.law]; rfl
      rw [hv]
      rw [Clock.size_succ] at lt
      exact ih ok.2 (by omega)

theorem above (a b p i : Nat) (g : Slots α) (x : α) {j : Nat} (hj : i < j) :
    push L a b p g x i j = g j := by
  induction i generalizing b p j g x with
  | zero => cases j with
    | zero => omega
    | succ j => rfl
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [push]
      split
      · rfl
      · exact ih _ _ _ _ (by omega)

-- A multiple of 2^d has no live nodes in the lowest d slots if d ≤ i.
theorem preserve_low {d i a b p : Nat} {g g' : Slots α} (di : d ≤ i)
    (aligned : 2^d ∣ p) (agree : ∀ j, d ≤ j → g' j = g j)
    (ok : Ready L a b p g i) : Ready L a b p g' i := by
  induction d generalizing b i p g g' with
  | zero =>
    have e : g' = g := funext (fun j => agree j (Nat.zero_le _))
    rwa [e]
  | succ d ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [Ready] at ok ⊢
      obtain ⟨v,hv⟩ := aligned
      rw [Nat.pow_succ, Nat.mul_right_comm] at hv
      have de : 2^d ∣ p/2 := ⟨v,by omega⟩
      exact ⟨by omega, ih (by omega) de (fun j hj => agree (j+1) (by omega)) ok.2⟩

theorem preserve_high {i a b p : Nat} {g g' : Slots α}
    (agree : ∀ j, j ≤ i → g' j = g j) (ok : Ready L a b p g i) :
    Ready L a b p g' i := by
  induction i generalizing b p g g' with
  | zero => rw [Ready,agree 0 (by omega)]; exact ok
  | succ i ih =>
    rw [Ready] at ok ⊢
    rw [agree 0 (by omega)]
    exact ⟨ok.1,ih (fun j hj => agree (j+1) (by omega)) ok.2⟩

end Carry
end Paths

/-! ## Reserve -/

namespace Paths.Clock
-- Aliasing lemma. Whenever lane i receives service, every larger
-- counter is aligned on a block of size 2^(i+1).
theorem aligned {m t i j : Nat} (h : bypass m i ≤ pos m t i) (ij : i < j) :
    size i ∣ pos m t j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have db : size i ∣ bypass m j :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : i+1 ≤ j+1))
        (Nat.dvd_mul_left _ _)
    rw [pos]
    apply Nat.dvd_add _ (Nat.dvd_trans db (Nat.dvd_mul_left _ _))
    by_cases e : i = j
    · subst j; rw [Nat.min_eq_right h]; exact db
    · rcases Nat.le_total (pos m t j) (bypass m j) with le | le
      · rw [Nat.min_eq_left le]; exact ih (by omega)
      · rw [Nat.min_eq_right le]; exact db

theorem aligned_progress {m t i j : Nat} (sel : Chosen m t i) (ij : i < j) :
    2^(i+1) ∣ progress m t j := by
  exact Nat.dvd_sub (aligned sel.2 ij)
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : i+1 ≤ j+1)) (Nat.dvd_mul_left _ _))

def select (m t : Nat) :=
  ((List.range m).find? (fun i => decide (bypass m i ≤ pos m t i))).getD 0

theorem select_spec {m : Nat} (hm : 0 < m) (t : Nat) :
    select m t < m ∧ Chosen m t (select m t) := by
  obtain ⟨i,hi,reach,stop⟩ := chooses hm t
  have find : (List.range m).find? (fun j => decide (bypass m j ≤ pos m t j)) = some i := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨by simp [stop],i,by simp [hi],by simp,?_⟩
    intro j hj
    simpa using reach j hj
  unfold select
  rw [find]
  exact ⟨hi,reach,stop⟩

theorem skipped {m t i j : Nat} (sel : Chosen m t i) (ne : j ≠ i) :
    charge m t j = 0 := by
  rcases charge_cases m t j with h|h
  · exact h
  · exact False.elim (ne (unique ((charge_iff ..).mp h) sel))

end Paths.Clock

namespace Paths.Bank
open Clock Carry
variable {α : Type} (L : Labels α) (A : Nat → Nat → Nat) (b m : Nat)

-- A i q is the start leaf of the target for lane i in period q.
def base (t i : Nat) := A i (t / period m i)

def Valid (t : Nat) (g : Slots α) : Prop :=
  ∀ i < m, Ready L (base A m t i) b (progress m t i) g i

def next (t : Nat) (g : Slots α) :=
  let i := select m t
  let p := progress m t i
  let a := base A m t i
  push L a b p g (L.val (a+p*2^b) b) i

theorem init (g : Slots α) : Valid L A b m 0 g := by
  intro i _
  rw [start_zero]
  exact empty ..

-- Before the time rollover, the single physical write realizes *every*
-- logical counter, including all lanes that did not receive service.
theorem simultaneous {t : Nat} {g : Slots α} (ok : Valid L A b m t g)
    {j : Nat} (hj : j < m) :
    Ready L (base A m t j) b (progress m t j + charge m t j)
      (next L A b m t g) j := by
  obtain ⟨_,sel⟩ := select_spec (m:=m) (by omega) t
  rcases Nat.lt_trichotomy j (select m t) with lt|e|gt
  · rw [skipped sel (by omega : j ≠ select m t),Nat.add_zero]
    have z : progress m t j = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (sel.1 j lt))
    rw [z]
    exact empty ..
  · subst j
    have c := (charge_iff ..).mpr sel
    have bound := capacity hj t
    rw [c] at bound ⊢
    exact advance L (ok _ hj) bound
  · rw [skipped sel (by omega : j ≠ select m t),Nat.add_zero]
    exact preserve_low L gt (aligned_progress sel gt)
      (fun u hu => above L _ _ _ _ _ _ hu) (ok _ hj)

theorem step {t : Nat} {g : Slots α} (ok : Valid L A b m t g) :
    Valid L A b m (t+1) (next L A b m t g) := by
  intro j hj
  have h := period_step hj t
  by_cases w : period m j ∣ t+1
  · rw [(h.1 w).1]
    exact empty ..
  · have e : base A m (t+1) j = base A m t j := by
      unfold base; rw [Nat.succ_div,ite_eq_right w,Nat.add_zero]
    rw [e,h.2 w]
    exact simultaneous L A b m ok hj

theorem deadline {t : Nat} {g : Slots α} (ok : Valid L A b m t g)
    {j : Nat} (hj : j < m) (w : period m j ∣ t+1) :
    next L A b m t g j = L.val (base A m t j) (b+(j+1)) := by
  have r := simultaneous L A b m ok hj
  rw [((period_step hj t).1 w).2] at r
  exact full L r

def run (g : Slots α) : Nat → Slots α
  | 0 => g
  | t+1 => next L A b m t (run g t)

theorem run_valid (g : Slots α) (t : Nat) : Valid L A b m t (run L A b m g t) := by
  induction t with
  | zero => exact init L A b m g
  | succ _ ih => exact step L A b m ih

theorem all_deadlines (g : Slots α) {j : Nat} (hj : j < m) (q : Nat) :
    run L A b m g (period m j * (q+1)) j = L.val (A j q) (b+(j+1)) := by
  have hp := period_pos (m:=m) (by omega) j
  let t := period m j * (q+1) - 1
  have e : period m j * (q+1) = t+1 := by
    have h : 0 < period m j * (q+1) := Nat.mul_pos hp (by omega)
    unfold t; omega
  have w : period m j ∣ t+1 := ⟨q+1,e.symm⟩
  have div : t / period m j = q := by
    have h := Nat.mul_div_cancel_left (q+1) hp
    rw [e,Nat.succ_div,ite_eq_left w] at h
    omega
  rw [e,run,deadline L A b m (run_valid L A b m g t) hj w,base,div]

-- Accesses are confined to finitely many slots, even though a total
-- function is convenient for specifying the in-place update.
theorem outside {t j : Nat} (hm : 0 < m) (hj : m ≤ j) (g : Slots α) :
    next L A b m t g j = g j :=
  above L _ _ _ _ _ _ (Nat.lt_of_lt_of_le (select_spec hm t).1 hj)

end Paths.Bank

/-! ## Semantics -/

namespace Paths
open Clock Carry Bank

-- Name each symbolic value by its input interval. Correctness of a merge
-- below requires a left and right premise of the derivation rule.
def nodes : Labels Node where
  val a j := ⟨a,j⟩
  merge a j _ _ := ⟨a,j+1⟩
  law _ _ := rfl

theorem push_valid_nodes {P : Node → Prop} {a b p i : Nat} {g : Slots Node}
    (ok : Ready nodes a b p g i) (lt : p < size i)
    (read : ∀ j ≤ i, Derives P (g j))
    (new : Derives P ⟨a+p*2^b,b⟩) :
    ∀ j, Derives P (push nodes a b p g ⟨a+p*2^b,b⟩ i j) ∨ i < j := by
  induction i generalizing b p g with
  | zero =>
    intro j
    cases j with
    | succ j => exact .inr (by omega)
    | zero =>
      left
      change p < 2 at lt
      rcases (show p = 0 ∨ p = 1 by omega) with e|e
      · subst p
        exact new
      · subst p
        have h := read 0 (by omega)
        rw [ok.1 rfl] at h
        rw [Nat.one_mul] at new
        exact Derives.join (a:=a) (j:=b) h new
  | succ i ih =>
    intro j
    rw [push]
    split
    · cases j with
      | zero => exact .inl new
      | succ j =>
        by_cases l : j+1 ≤ i+1
        · exact .inl (read _ l)
        · exact .inr (by omega)
    · rename_i h
      have odd : p%2 = 1 := by omega
      have l := read 0 (by omega)
      rw [ok.1 odd] at l
      rw [odd_place odd] at new
      have merged : Derives P ⟨a+p/2*2^(b+1), b+1⟩ :=
        Derives.join (a:=pairBase a b p) (j:=b) l new
      rw [size_succ] at lt
      cases j with
      | zero => exact .inl (read 0 (by omega))
      | succ j =>
        rcases ih ok.2 (by omega) (fun z l => read (z+1) (by omega)) merged j with hd|gt
        · exact .inl hd
        · exact .inr (by omega)

def chunkStart (A : Nat → Nat → Nat) (b m t : Nat) :=
  let i := select m t
  base A m t i + progress m t i * 2^b

theorem bank_derives {A : Nat → Nat → Nat} {b m t : Nat} {g : Slots Node}
    {P : Node → Prop} (hm : 0 < m)
    (ok : Valid nodes A b m t g) (read : ∀ j < m, P (g j))
    (chunk : Derives P ⟨chunkStart A b m t,b⟩) :
    ∀ j < m, Derives P (next nodes A b m t g j) := by
  intro j hj
  obtain ⟨l,sel⟩ := select_spec hm t
  have lim := capacity l t
  rw [(charge_iff ..).mpr sel] at lim
  rcases push_valid_nodes (ok _ l) lim
    (P:=P) (fun v e => .read (read v (by omega))) chunk j with h|gt
  · exact h
  · unfold Bank.next
    simp only [above nodes _ _ _ _ _ _ gt]
    exact .read (read _ hj)

theorem chunk_fit {A : Nat → Nat → Nat} {b m t N : Nat}
    (hm : 0 < m) (fits : ∀ i < m, ∀ q, A i q + 2^(b+(i+1)) ≤ N) :
    chunkStart A b m t + 2^b ≤ N := by
  obtain ⟨hi,sel⟩ := select_spec hm t
  let i := select m t
  have lim := capacity hi t
  rw [(charge_iff ..).mpr sel] at lim
  have z := Nat.mul_le_mul_right (2^b) lim
  rw [Nat.add_mul,Nat.one_mul] at z
  have f := fits i hi (t / period m i)
  rw [Nat.pow_add, Nat.mul_comm (2^b)] at f
  unfold size at z
  change base A m t i + progress m t i * 2^b + 2^b ≤ N
  unfold base
  exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..))
    (Nat.le_trans (Nat.add_le_add_left z _) f)

end Paths

/-! ## Timeline -/

namespace Paths.RealTime
open Clock Bank

-- A block has 2^(b+1) updates. The first m destinations get ticks.
def height (b m : Nat) := b+1+m+1
def elapsed (b m n : Nat) :=
  n / 2^(b+1) * m + min m (n % 2^(b+1))

theorem elapsed_step {b m : Nat} (small : m < 2^(b+1)) (x : Nat) :
    elapsed b m (x+1) = elapsed b m x ∨
      (0 < m ∧ ¬2^(b+1) ∣ x+1 ∧ elapsed b m (x+1) = elapsed b m x + 1) := by
  have e := Nat.mod_add_div x (2^(b+1))
  have f := Nat.mod_add_div (x+1) (2^(b+1))
  unfold elapsed
  rw [Nat.succ_div] at f ⊢
  by_cases w : 2^(b+1) ∣ x+1
  · left
    have z := Nat.mod_eq_zero_of_dvd w
    rw [ite_eq_left w,Nat.mul_add,Nat.mul_one,z] at f
    rw [ite_eq_left w,Nat.add_mul,Nat.one_mul,z]
    have bound : m ≤ x%2^(b+1) := by omega
    rw [Nat.min_eq_left bound]
    simp
  · rw [ite_eq_right w] at f
    simp only [Nat.add_zero] at f
    rw [ite_eq_right w,Nat.add_zero]
    have v : (x+1)%2^(b+1) = x%2^(b+1)+1 := by omega
    rw [v]
    omega

-- All periods fit in the height-H tree. The final, unused target of
-- a lane is clipped to the leftmost subtree to keep every address valid.
def target (b m i q : Nat) : Nat :=
  let j := b+(i+1)
  let n := 2^(j+1)*(q+1)
  if n < 2^(height b m) then n+2^j else 0

theorem target_fits (b m : Nat) (i : Nat) (hi : i < m) (q : Nat) :
    target b m i q + 2^(b+(i+1)) ≤ 2^(height b m) := by
  have l : b+(i+1) < height b m := by unfold height; omega
  simp only [target]
  split
  · rename_i live
    rw [Nat.add_assoc,←Nat.two_pow_succ]
    exact room live l (Nat.dvd_mul_right _ _)
  · rw [Nat.zero_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem elapsed_due {b m i q : Nat} :
    elapsed b m (2^(b+(i+1)+1)*(q+1)) = period m i * (q+1) := by
  have factor : 2^(b+(i+1)+1) = 2^(b+1)*size i := by
    rw [show b+(i+1)+1 = b+1+(i+1) by omega,Nat.pow_add]; rfl
  unfold elapsed period
  rw [factor,Nat.mul_assoc,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
    Nat.mul_mod_right, Nat.mul_comm (size i*(q+1)) m, Nat.mul_assoc]
  simp

/-- State after n updates. Its first m slots are the only retained values.
Run is a mathematical history, not a requirement to replay old ticks. -/
def initial : Slots Node := fun _ => ⟨0,0⟩
def bank (b m n : Nat) :=
  run nodes (target b m) b m initial (elapsed b m n)

theorem ready_right {b m n j : Nat} (inside : n < 2^(height b m)) (pos : 0 < n)
    (lo : b+1 ≤ j) (w : 2^(j+1) ∣ n) :
    ∃ i < m, bank b m n i = ⟨n + 2^j,j⟩ := by
  have len := Nat.le_of_dvd pos w
  have less : j+1 < height b m := by
    by_cases h : height b m ≤ j+1
    · have h' := Nat.pow_le_pow_right (n:=2) (by decide) h; omega
    · omega
  let i := j-(b+1)
  have ji : j = b+(i+1) := by unfold i; omega
  have im : i < m := by unfold height at less; omega
  obtain ⟨q,hq⟩ := w
  cases q with
  | zero => simp at hq; omega
  | succ q =>
    refine ⟨i,im,?_⟩
    rw [ji] at hq
    rw [hq] at inside
    unfold bank
    rw [hq,elapsed_due,all_deadlines _ _ _ _ _ im]
    simp only [target,ite_eq_left inside,nodes,ji]

theorem due_no_write {b m x j : Nat} (small : m < 2^(b+1)) (lo : b+1 ≤ j)
    (w : 2^(j+1) ∣ x+1) : bank b m x = bank b m (x+1) := by
  have e : 2^(b+1) ∣ x+1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : b+1 ≤ j+1)) w
  rcases elapsed_step small x with t | ⟨_,p,_⟩
  · unfold bank; rw [t]
  · exact False.elim (p e)

end Paths.RealTime

/-! ## Traversal -/

namespace Paths

/-- A retained-state traversal in the forward node model. Setup is free.
Every transition gets a log of leaf calls. All next retained labels must
be derivable from just that log, the current path, and the current extras.
There is no within-step space limit in this definition. -/
structure Plan (H M T : Nat) where
  cache : Nat → List Node
  log : Nat → List Nat
  space : ∀ x, x < 2^H → (cache x).length ≤ M
  cost : ∀ x, x+1 < 2^H → (log x).length ≤ T
  localLeaves : ∀ x, x+1 < 2^H → ∀ y ∈ log x, y < 2^H
  produce : ∀ x, x+1 < 2^H → ∀ v, path H (x+1) v ∨ v ∈ cache (x+1) →
    Derives (Supply (path H x) (cache x) (log x)) v

theorem global_lower {k m T : Nat} (p : Plan (k+m+1) m T) : 2^k ≤ T := by
  let a := 2^(k+m)
  have pos : 0 < a := Nat.two_pow_pos _
  have lim : 2^(k+m+1) = a+a := Nat.two_pow_succ _
  have inrange : a-1+1 < 2^(k+m+1) := by omega
  have l := p.cost (a-1) inrange
  apply Nat.le_trans _ l
  refine resident_lower k m (p.cache (a-1)) _ (p.space _ (by omega)) ?_
  intro v hv
  have pathnew : path (k+m+1) (a-1+1) v := by
    rw [Nat.sub_add_cancel pos]; exact midpoint_new hv
  apply Derives.mono (P := Supply (path (k+m+1) (a-1)) (p.cache (a-1)) (p.log (a-1)))
    _ (p.produce _ inrange v (.inl pathnew))
  intro w hw
  exact Or.imp midpoint_old id hw

namespace RealTime
open Clock Bank
def extra (b m x : Nat) : List Node :=
  List.ofFn (fun i : Fin m => bank b m x i)

theorem extra_mem {i m : Nat} (hi : i < m) (b x : Nat) :
    bank b m x i ∈ extra b m x :=
  List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩

-- At a boundary, charge the old leaf and the new siblings. Otherwise,
-- an entire short block can be regenerated (one leaf may be unused).
def lowLog (d x : Nat) : List Nat :=
  if 2^d ∣ x+1 then x :: List.range' (x+1+1) (2^d-1)
  else List.range' (x+1-(x+1)%2^d) (2^d)

theorem low_length (d x : Nat) : (lowLog d x).length = 2^d := by
  have hp := Nat.two_pow_pos d
  unfold lowLog; split <;> simp only [List.length_cons,List.length_range'] <;> omega

def raw (b m x : Nat) : List Nat :=
  if 2^(b+1) ∣ x+1 then lowLog (b+1) x
  else lowLog b x ++
    (if elapsed b m (x+1) = elapsed b m x then []
     else List.range' (chunkStart (target b m) b m (elapsed b m x)) (2^b))

def calls (b m x : Nat) : List Nat :=
  (raw b m x).filter (fun z => decide (z < 2^(height b m)))

theorem calls_length (b m x : Nat) : (calls b m x).length ≤ 2^(b+1) := by
  apply Nat.le_trans (List.length_filter_le _ _)
  have pp := Nat.two_pow_pos b
  unfold raw
  split
  · exact Nat.le_of_eq (low_length _ _)
  · split <;> simp only [List.length_append, List.length_range', List.length_nil,
      low_length,Nat.two_pow_succ] <;> omega

theorem interval_mem {a x l : Nat} (lo : a ≤ x) (hi : x < a+l) :
    x ∈ List.range' a l :=
  List.mem_range'.mpr ⟨x-a,by omega,by omega⟩

theorem in_calls {x z b m : Nat} (h : z ∈ raw b m x) (v : z < 2^(height b m)) :
    z ∈ calls b m x := List.mem_filter.mpr ⟨h,decide_eq_true v⟩

theorem low_current (d x : Nat) : x ∈ lowLog d x := by
  unfold lowLog
  split
  · exact List.mem_cons.mpr (.inl rfl)
  · rename_i h
    have ne := mt Nat.dvd_iff_mod_eq_zero.mpr h
    have lt := Nat.mod_lt (x+1) (Nat.two_pow_pos d)
    have le := Nat.mod_le (x+1) (2^d)
    exact interval_mem (by omega) (by omega)

theorem low_right {d x j y : Nat} (lt : j < d) (w : 2^(j+1) ∣ x+1)
    (l : x+1+2^j ≤ y) (r : y < x+1+2^j+2^j) : y ∈ lowLog d x := by
  have pow := Nat.pow_le_pow_right (n:=2) (by decide) lt
  have pos := Nat.two_pow_pos j
  have step := Nat.two_pow_succ j
  unfold lowLog
  split
  · exact List.mem_cons.mpr (.inr (interval_mem (by omega) (by omega)))
  · have div := Nat.pow_dvd_pow 2 lt
    have rem : 2^(j+1) ∣ (x+1)%2^d := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ div]
      exact Nat.mod_eq_zero_of_dvd w
    have h := Nat.mod_lt (x+1) (Nat.two_pow_pos d)
    have size := Nat.le_of_dvd (by omega : 0 < 2^d - (x+1)%2^d) (Nat.dvd_sub div rem)
    have le := Nat.mod_le (x+1) (2^d)
    exact interval_mem (by omega) (by omega)

theorem current {x b m : Nat} (ok : x+1 < 2^(height b m)) :
    x ∈ calls b m x := by
  apply in_calls _ (by omega)
  unfold raw
  split
  · exact low_current ..
  · exact List.mem_append.mpr (.inl (low_current ..))

def avail (b m x : Nat) :=
  Supply (path (height b m) x) (extra b m x) (calls b m x)

theorem right_source {b m x : Nat} (small : m < 2^(b+1)) (inside : x+1 < 2^(height b m))
    (j : Nat) (hi : j < height b m) (w : 2^(j+1) ∣ x+1) :
    Derives (avail b m x) ⟨x+1+2^j,j⟩ := by
  by_cases lo : b+1 ≤ j
  · obtain ⟨i,lim,e⟩ := ready_right inside (by omega) lo w
    rw [←due_no_write small lo w] at e
    rw [←e]
    exact .read (.inr (.inl (extra_mem lim ..)))
  · have fit := room inside hi w
    rw [Nat.two_pow_succ] at fit
    apply from_leaves
    intro y l r
    refine .inr (.inr ⟨rfl,in_calls (z:=y) ?_ (by omega)⟩)
    unfold raw
    split
    · exact low_right (by omega) w l r
    · rename_i no
      have lt : j < b := by
        by_cases h : j = b
        · subst j; exact False.elim (no w)
        · omega
      exact List.mem_append.mpr (.inl (low_right lt w l r))

theorem bank_source {b m x : Nat} (small : m < 2^(b+1)) :
    ∀ v ∈ extra b m (x+1), Derives (avail b m x) v := by
  intro v mem
  obtain ⟨i,ei⟩ := List.mem_ofFn.mp mem
  change bank b m (x+1) i.val = v at ei
  rw [←ei]
  rcases elapsed_step small x with eq | ⟨hm,free,advance⟩
  · have u : bank b m (x+1) = bank b m x := by unfold bank; rw [eq]
    rw [u]
    exact .read (.inr (.inl (extra_mem i.isLt ..)))
  · have chunk : Derives (avail b m x)
        ⟨chunkStart (target b m) b m (elapsed b m x),b⟩ := by
      apply from_leaves
      intro y l r
      have h := chunk_fit (t:=elapsed b m x) hm (target_fits b m)
      refine .inr (.inr ⟨rfl,in_calls (z:=y) ?_ (by omega)⟩)
      have ne : elapsed b m (x+1) ≠ elapsed b m x := by omega
      rw [raw,ite_eq_right free,ite_eq_right ne]
      exact List.mem_append.mpr (.inr (interval_mem l r))
    unfold bank
    rw [advance,run]
    exact bank_derives hm (run_valid nodes (target b m) b m initial (elapsed b m x))
      (fun _ hj => .inr (.inl (extra_mem hj b x))) chunk i i.isLt

def construct (b m T : Nat) (small : m < 2^(b+1)) (budget : 2^(b+1) ≤ T) :
    Plan (height b m) m T where
  cache := extra b m
  log := calls b m
  space _ _ := by simp [extra]
  cost x _ := Nat.le_trans (calls_length b m x) budget
  localLeaves _ _ _ mem := of_decide_eq_true (List.mem_filter.mp mem).2
  produce x inside v asks := by
    rcases asks with h|h
    · exact next_path (P:=avail b m x) (fun _ old => .inl old)
        (.inr (.inr ⟨rfl,current inside⟩)) (right_source small inside) v h
    · exact bank_source small v h

/-- A matching bound for all admitted parameters. No assumption about
the order, placement or alignment of cached subtrees in the lower bound. -/
theorem exact_threshold (b m T : Nat) (small : m < 2^(b+1)) :
    Nonempty (Plan (b+1+m+1) m T) ↔ 2^(b+1) ≤ T := by
  constructor
  · rintro ⟨p⟩; exact global_lower p
  · intro h; exact ⟨construct b m T small h⟩

theorem height_twenty (T : Nat) : Nonempty (Plan 20 14 T) ↔ 32 ≤ T :=
  exact_threshold 4 14 T (by decide)

theorem one_more_slot (T : Nat) : Nonempty (Plan 20 15 T) ↔ 16 ≤ T :=
  exact_threshold 3 15 T (by decide)

end RealTime
end Paths

/-! ## Machine -/

/-! Operational peak-space model. S ordinary node cells plus a single
transient accumulator. Indices of every read/write are required to be
strictly below S. A combine consumes a left register and a right
accumulator and overwrites the accumulator. -/
namespace Paths.Machine

structure State where
  mem : Slots Node
  acc : Node

def save (s : State) (i : Nat) : State :=
  ⟨fun j => if j = i then s.acc else s.mem j, s.acc⟩

@[simp] theorem saved (s : State) (i : Nat) : (save s i).mem i = s.acc := by
  simp [save]

theorem other (s : State) {i j : Nat} (ne : j ≠ i) :
    (save s i).mem j = s.mem j := by simp [save, ne]

inductive Exec (S N : Nat) : State → State → Nat → Nat → Prop
  | idle (s) : Exec S N s s 0 0
  | leaf (s) {x} : x < N → Exec S N s ⟨s.mem,⟨x,0⟩⟩ 1 0
  | load (s) {i} : i < S → Exec S N s ⟨s.mem,s.mem i⟩ 0 0
  | store (s) {i} : i < S → Exec S N s (save s i) 0 0
  | merge {s i a j} : i < S → s.mem i = ⟨a,j⟩ → s.acc = ⟨a+2^j,j⟩ →
      Exec S N s ⟨s.mem,⟨a,j+1⟩⟩ 0 1
  | seq {s u z l₁ l₂ f₁ f₂} : Exec S N s u l₁ f₁ → Exec S N u z l₂ f₂ →
      Exec S N s z (l₁+l₂) (f₁+f₂)

variable {S N : Nat}

theorem Exec.count {s z : State} {l f l' f' : Nat}
    (e : Exec S N s z l f) (hl : l = l') (hf : f = f') : Exec S N s z l' f' := by
  rwa [←hl,←hf]

def Frame (r : Nat) (s z : State) : Prop := ∀ i, r ≤ i → z.mem i = s.mem i

theorem pow_gap (d : Nat) : d+1 ≤ 2^d := by
  induction d with
  | zero => decide
  | succ d ih => rw [Nat.two_pow_succ]; omega

/-- A left-first tree evaluation uses exactly d low cells plus the
accumulator and leaves all cells ≥ d untouched. -/
theorem root (s : State) {d a : Nat} (space : d ≤ S) (bound : a+2^d ≤ N) :
    ∃ z, Exec S N s z (2^d) (2^d-1) ∧ z.acc = ⟨a,d⟩ ∧ Frame d s z := by
  induction d generalizing a s with
  | zero =>
    simp only [Nat.pow_zero] at bound
    exact ⟨_,.leaf s (by omega : a < N),rfl,fun _ _ => rfl⟩
  | succ d ih =>
    have hp := Nat.two_pow_pos d
    rw [Nat.two_pow_succ] at bound
    obtain ⟨u,e₁,hu,f₁⟩ := ih s (a:=a) (by omega) (by omega)
    have e₂ : Exec S N u (save u d) 0 0 := .store _ (by omega)
    obtain ⟨v,e₃,hv,fr⟩ := ih (save u d) (a:=a+2^d) (by omega) (by omega)
    have l : v.mem d = ⟨a,d⟩ := by rw [fr d (by omega),saved,hu]
    have e₄ : Exec S N v ⟨v.mem,⟨a,d+1⟩⟩ 0 1 := .merge (by omega : d < S) l hv
    refine ⟨_,(e₁.seq (e₂.seq (e₃.seq e₄))).count
      (by rw [Nat.two_pow_succ]; omega) (by rw [Nat.two_pow_succ]; omega),rfl,?_⟩
    intro i hi
    change v.mem i = _
    rw [fr i (by omega),other _ (by omega)]
    exact f₁ i (by omega)

-- The current path occupies the first H cells. The bank is above it.
def View (s : State) (H x : Nat) : Prop :=
  ∀ j < H, s.mem j = ⟨sib x j,j⟩

def Matches (s : State) (off count : Nat) (g : Slots Node) : Prop :=
  ∀ j < count, s.mem (off+j) = g j

theorem sibling_fits {H x j : Nat} (hx : x < 2^H) (hj : j < H) :
    sib x j + 2^j ≤ 2^H := by
  let a := x - x%2^(j+1)
  have p := Nat.two_pow_pos j
  have q := Nat.mod_add_div x (2^(j+1))
  have le := Nat.mod_le x (2^(j+1))
  have e : a = 2^(j+1) * (x/2^(j+1)) := by unfold a; omega
  have w : 2^(j+1) ∣ a := ⟨_,e⟩
  have lim := room (n:=a) (by unfold a; omega) hj w
  have rem := Nat.mod_add_div (x/2^j) 2
  rw [Nat.div_div_eq_div_mul,←pow_step] at rem
  have r := Nat.mod_two_eq_zero_or_one (x/2^j)
  let u := x/2^(j+1)
  have a' : a = (2*u)*2^j := by
    rw [e,pow_step j,Nat.mul_assoc,Nat.mul_comm (2^j)]; rfl
  unfold sib
  simp only
  rcases r with z|z
  · rw [ite_eq_left z,show x/2^j=2*u by unfold u; omega, Nat.add_mul,Nat.one_mul,←a']
    rw [Nat.two_pow_succ] at lim
    omega
  · rw [ite_eq_right (by omega : ¬ x/2^j%2 = 0),
      show x/2^j-1=2*u by unfold u; omega, ←a']
    rw [Nat.two_pow_succ] at lim
    omega

/-- Rebuild all siblings below d, in descending order. -/
theorem rebuild (s : State) {H x d : Nat} (hx : x < 2^H) (dh : d ≤ H) (sp : H ≤ S) :
    ∃ z, Exec S (2^H) s z (2^d-1) (2^d-1-d) ∧ View z d x ∧ Frame d s z := by
  induction d generalizing s with
  | zero => exact ⟨s,.idle _,by intro j hj; omega,fun _ _ => rfl⟩
  | succ d ih =>
    obtain ⟨u,e₁,hu,f₁⟩ := root s (S:=S) (by omega : d ≤ S)
      (sibling_fits hx (by omega : d < H))
    have e₂ : Exec S (2^H) u (save u d) 0 0 := .store _ (by omega)
    obtain ⟨v,e₃,hv,f₃⟩ := ih (save u d) (by omega)
    have hp := pow_gap d
    refine ⟨v,(e₁.seq (e₂.seq e₃)).count (by rw [Nat.two_pow_succ]; omega)
      (by rw [Nat.two_pow_succ]; omega),?_,?_⟩
    · intro j hj
      by_cases c : j = d
      · subst j; rw [f₃ d (by omega),saved,hu]
      · exact hv _ (by omega)
    · intro i hi
      rw [f₃ i (by omega),other _ (by omega),f₁ i (by omega)]

end Paths.Machine

/-! ## High -/

namespace Paths.Machine
open RealTime

theorem last_change {n H : Nat} (pos : 0 < n) (inside : n < 2^H) :
    ∃ t < H, 2^t ∣ n ∧ ¬2^(t+1) ∣ n := by
  have no : ¬2^H ∣ n := fun h => Nat.not_le_of_lt inside (Nat.le_of_dvd pos h)
  clear inside
  induction H with
  | zero => simp at no
  | succ H ih =>
    by_cases w : 2^H ∣ n
    · exact ⟨H,by omega,w,no⟩
    · obtain ⟨t,l,p⟩ := ih w
      exact ⟨t,by omega,p⟩

theorem regular {x t j : Nat} (no : ¬2^(t+1) ∣ x+1) (lt : t < j) :
    sib (x+1) j = sib x j :=
  stable (fun h => no (Nat.dvd_trans (Nat.pow_dvd_pow _ lt) h))

theorem fold_exec {S H x t : Nat} {s : State} (bound : x < 2^H)
    (sp : t ≤ S) (old : View s H x) (ht : t ≤ H) (w : 2^t ∣ x+1) :
    Exec S (2^H) s ⟨s.mem,⟨x+1-2^t,t⟩⟩ 1 t := by
  induction t with
  | zero =>
    rw [Nat.pow_zero,Nat.add_sub_cancel]
    exact .leaf _ bound
  | succ t ih =>
    have e := ih (by omega) (by omega) (twodiv w).1
    have lp := sib_prev w
    have left := old t (by omega)
    rw [show sib x t = x+1-2^(t+1) by omega] at left
    let u : State := ⟨s.mem,⟨x+1-2^t,t⟩⟩
    have right : u.acc = ⟨x+1-2^(t+1) + 2^t,t⟩ := by
      rw [Nat.two_pow_succ] at lp ⊢
      change Node.mk (x+1-2^t) t = _
      congr 1; omega
    have op : Exec S (2^H) u ⟨s.mem,⟨x+1-2^(t+1),t+1⟩⟩ 0 1 :=
      .merge (by omega : t < S) left right
    exact e.seq op

-- During a carry from t, the new right roots at d,...,t-1 have
-- already matured in the corresponding reserve cells.
theorem scatter {H M d x : Nat} (s : State) (t : Nat) (lim : t ≤ H)
    (roots : ∀ j, d ≤ j → j < t → ∃ i < M, s.mem (H+i) = ⟨sib x j,j⟩) :
    ∃ z, Exec (H+M) (2^H) s z 0 0 ∧
      (∀ j, d ≤ j → j < t → z.mem j = ⟨sib x j,j⟩) ∧ Frame t s z := by
  induction t with
  | zero => exact ⟨s,.idle _,by intro j _ hj; omega,fun _ _ => rfl⟩
  | succ t ih =>
    by_cases a : d ≤ t
    · obtain ⟨u,e,p,f⟩ := ih (by omega) (fun j l r => roots j l (by omega))
      obtain ⟨i,l,y⟩ := roots t a (by omega)
      let v : State := ⟨u.mem,u.mem (H+i)⟩
      have load : Exec (H+M) (2^H) u v 0 0 := .load _ (by omega : H+i < H+M)
      have store : Exec (H+M) (2^H) v (save v t) 0 0 := .store _ (by omega)
      refine ⟨_,(e.seq load).seq store,?_,?_⟩
      · intro j b c
        by_cases same : j = t
        · subst j; rw [saved]; exact (f (H+i) (by omega)).trans y
        · rw [other _ same]; exact p _ b (by omega)
      · intro j b
        rw [other _ (by omega)]; exact f _ (by omega)
    · exact ⟨s,.idle _,by intro j l r; omega,fun _ _ => rfl⟩

def High (s : State) (d H n : Nat) := ∀ j, d ≤ j → j < H → s.mem j = ⟨sib n j,j⟩

theorem refresh {b m x t d : Nat} {s : State}
    (inside : x+1 < 2^(height b m)) (ht : t < height b m)
    (w : 2^t ∣ x+1) (no : ¬2^(t+1) ∣ x+1)
    (cut : t ≤ d ∨ b+1 ≤ d) (small : m < 2^(b+1))
    (old : View s (height b m) x)
    (savedBank : Matches s (height b m) m (bank b m x)) :
    ∃ u l f, Exec (height b m+m) (2^(height b m)) s u l f ∧ l ≤ 1 ∧ f ≤ t ∧
      High u d (height b m) (x+1) ∧ Frame (height b m) s u := by
  let H := height b m
  by_cases dt : d ≤ t
  · let v : State := ⟨s.mem,⟨x+1-2^t,t⟩⟩
    have e : Exec (H+m) (2^H) s v 1 t := fold_exec (H:=height b m) (by omega) (by unfold H; omega : t ≤ H+m)
      old (by omega) w
    have st : Exec (H+m) (2^H) v (save v t) 0 0 := .store _ (by unfold H; omega)
    have supply : ∀ j, d ≤ j → j < t →
        ∃ i < m, (save v t).mem (H+i) = ⟨sib (x+1) j,j⟩ := by
      intro j dj jt
      have div := Nat.dvd_trans (Nat.pow_dvd_pow 2 jt) w
      have lo : b+1 ≤ j := by omega
      obtain ⟨i,im,r⟩ := ready_right inside (by omega) lo div
      rw [←due_no_write small lo div] at r
      refine ⟨i,im,?_⟩
      rw [other _ (by unfold H; omega),sib_right div]
      exact (savedBank i im).trans r
    obtain ⟨z,op,rights,big⟩ := scatter (save v t) t (by unfold H; omega) supply
    refine ⟨z,1,t,(e.seq st).seq op,by omega,by omega,?_,?_⟩
    · intro j dj jh
      rcases Nat.lt_trichotomy j t with l|eq|g
      · exact rights _ dj l
      · subst j
        rw [big _ (by omega),saved]
        have hv := sib_left w no
        change Node.mk (x+1-2^t) t = _
        congr 1; omega
      · rw [big _ (by omega),other _ (by omega),regular no g]
        exact old _ jh
    · intro j hj
      rw [big _ (by omega),other _ (by omega)]
  · refine ⟨s,0,0,.idle _,by omega,by omega,?_,fun _ _ => rfl⟩
    intro j dj jh
    rw [regular no (by omega : t < j)]; exact old j jh

end Paths.Machine

/-! ## Physical -/

namespace Paths.Machine
open Clock Bank Carry RealTime

def FixedOutside (s z : State) (off i : Nat) :=
  ∀ j, j < off ∨ off+i < j → z.mem j = s.mem j

-- Realize the functional push using one accumulator. No spare bank cell.
theorem physical_push {S N off a b p i : Nat} {g : Slots Node} {s : State}
    (cap : off+i < S) (match₀ : Matches s off (i+1) g)
    (ok : Ready nodes a b p g i) (lt : p < size i)
    (input : s.acc = ⟨a+p*2^b,b⟩) :
    ∃ z f, Exec S N s z 0 f ∧ f ≤ i+1 ∧
      Matches z off (i+1) (push nodes a b p g ⟨a+p*2^b,b⟩ i) ∧
      FixedOutside s z off i := by
  induction i generalizing off b p g s with
  | zero =>
    change p < 2 at lt
    rcases (show p = 0 ∨ p = 1 by omega) with e|e
    · subst p
      refine ⟨_,0,.store s (by omega : off < S),by omega,?_,?_⟩
      · intro j hj
        have h : j = 0 := by omega
        subst j
        rw [Nat.add_zero off,saved,input]; rfl
      · intro j hj
        exact other _ (by omega)
    · subst p
      have left : s.mem off = ⟨a,b⟩ := (match₀ 0 (by omega)).trans (ok.1 rfl)
      rw [Nat.one_mul] at input
      have step : Exec S N s ⟨s.mem,⟨a,b+1⟩⟩ 0 1 :=
        .merge (by omega : off < S) left input
      refine ⟨_,1,step.seq (.store _ (by omega : off < S)),by omega,?_,?_⟩
      · intro j hj
        have h : j = 0 := by omega
        subst j
        rw [Nat.add_zero off,saved]; rfl
      · intro j hj
        rw [other _ (by omega)]
  | succ i ih =>
    have ho : off < S := by omega
    rw [push]
    split
    · refine ⟨_,0,.store s ho,by omega,?_,?_⟩
      · intro j hj
        cases j with
        | zero => rw [Nat.add_zero off,saved,input]; rfl
        | succ j =>
          rw [other _ (by omega)]; exact match₀ _ hj
      · intro j hj; exact other _ (by omega)
    · rename_i ne
      have odd : p%2 = 1 := by omega
      have left : s.mem off = ⟨pairBase a b p,b⟩ :=
        (match₀ 0 (by omega)).trans (ok.1 odd)
      rw [odd_place odd] at input
      let v : State := ⟨s.mem,⟨pairBase a b p,b+1⟩⟩
      have step : Exec S N s v 0 1 := .merge ho left input
      have htail : Matches v (off+1) (i+1) (tail g) := by
        intro j hj
        rw [show off+1+j = off+(j+1) by omega]
        exact match₀ (j+1) (by omega)
      rw [size_succ] at lt
      obtain ⟨z,f,e,l,h,fr⟩ := ih (by omega) htail ok.2 (by omega) rfl
      refine ⟨z,1+f,step.seq e,by omega,?_,?_⟩
      · intro j hj
        cases j with
        | zero =>
          rw [Nat.add_zero,fr _ (.inl (by omega))]
          exact match₀ 0 (by omega)
        | succ j =>
          rw [show off+j.succ = off+1+j by omega]
          exact h j (by omega)
      · intro j hj
        exact fr j (by omega)

-- The bank changes only on an actual tick. The bottom b cells first
-- evaluate a chunk. Everything between b and H is preserved.
theorem tick_at {b m x off : Nat} {s : State}
    (lim : b ≤ off) (hm : 0 < m) (adv : elapsed b m (x+1) = elapsed b m x + 1)
    (old : Matches s (off) m (bank b m x)) :
    ∃ z f, Exec (off+m) (2^(height b m)) s z (2^b) f ∧
      f ≤ 2^b-1+m ∧ Matches z (off) m (bank b m (x+1)) ∧
      (∀ j, b ≤ j → j < off → z.mem j = s.mem j) := by
  let t := elapsed b m x
  let A := target b m
  let g := bank b m x
  let i := select m t
  let a := base A m t i
  let p := progress m t i
  obtain ⟨hi,sel⟩ := select_spec hm t
  have lt : p < size i := by
    have r := capacity hi t
    rw [(charge_iff ..).mpr sel] at r
    exact r
  have ok : Ready nodes a b p g i := run_valid nodes A b m initial t i hi
  have fit := chunk_fit (t:=t) hm (target_fits b m)
  obtain ⟨u,ev,v,fr⟩ := root s (by omega : b ≤ off+m) fit
  have us : Matches u off (i+1) g := by
    intro j hj
    rw [fr _ (by omega)]
    exact old j (Nat.lt_of_lt_of_le hj hi)
  obtain ⟨z,f,op,fc,low,fixed⟩ := physical_push (N:=2^(height b m))
    (Nat.add_lt_add_left hi off) us ok lt v
  refine ⟨z,_,ev.seq op,by omega,?_,?_⟩
  · intro j hj
    unfold bank
    rw [adv,run]
    by_cases le : j ≤ i
    · exact low _ (by omega)
    · have e : z.mem (off+j) = s.mem (off+j) :=
        (fixed _ (.inr (by omega))).trans (fr _ (by omega))
      change z.mem (off+j) = next nodes A b m t g j
      unfold Bank.next
      exact e.trans ((old j hj).trans (above nodes a b p i g _ (by omega : i < j)).symm)
  · intro j l r
    exact (fixed _ (.inl r)).trans (fr _ l)

theorem tick_exec {b m x : Nat} {s : State}
    (hm : 0 < m) (adv : elapsed b m (x+1) = elapsed b m x + 1)
    (old : Matches s (height b m) m (bank b m x)) :
    ∃ z f, Exec (height b m+m) (2^(height b m)) s z (2^b) f ∧
      f ≤ 2^b-1+m ∧ Matches z (height b m) m (bank b m (x+1)) ∧
      (∀ j, b ≤ j → j < height b m → z.mem j = s.mem j) :=
  tick_at (by unfold height; omega) hm adv old

end Paths.Machine

/-! ## Peak -/

namespace Paths.Machine
open RealTime

def Invariant (b m x : Nat) (s : State) :=
  View s (height b m) x ∧ Matches s (height b m) m (bank b m x)

theorem finish {b m x d : Nat} {s : State}
    (inside : x+1 < 2^(height b m)) (limit : d ≤ height b m)
    (high : High s d (height b m) (x+1))
    (aux : Matches s (height b m) m (bank b m (x+1))) :
    ∃ z, Exec (height b m+m) (2^(height b m)) s z (2^d-1) (2^d-1-d) ∧
      Invariant b m (x+1) z := by
  obtain ⟨z,e,low,f⟩ := rebuild s inside limit (Nat.le_add_right _ m)
  refine ⟨z,e,?_,?_⟩
  · intro j jh
    by_cases l : j < d
    · exact low j l
    · exact (f j (by omega)).trans (high _ (by omega) jh)
  · intro j jm
    exact (f _ (by omega)).trans (aux _ jm)

/-- Per-transition space includes the current H-node path, m bank
cells and the single transient value in State.acc. -/
theorem peak_step {b m x : Nat} {s : State} (small : m < 2^(b+1))
    (inside : x+1 < 2^(height b m)) (ok : Invariant b m x s) :
    ∃ z l f, Exec (height b m+m) (2^(height b m)) s z l f ∧
      l ≤ 2^(b+1) ∧ f ≤ 2^(b+1)-1+m ∧ Invariant b m (x+1) z := by
  obtain ⟨prev,prior⟩ := ok
  obtain ⟨t,ht,w,no⟩ := last_change (by omega) inside
  have eqH : height b m = b+1+m+1 := rfl
  by_cases big : 2^(b+1) ∣ x+1
  · obtain ⟨u,l,f,e,cl,cf,hi,fr⟩ :=
      refresh (d:=b+1) inside ht w no (.inr (Nat.le_refl _)) small prev prior
    have keep : Matches u (height b m) m (bank b m (x+1)) := by
      rcases elapsed_step small x with q | ⟨_,ne,_⟩
      · have a : bank b m (x+1) = bank b m x := by unfold bank; rw [q]
        rw [a]
        exact fun j hj => (fr _ (by omega)).trans (prior j hj)
      · exact False.elim (ne big)
    obtain ⟨z,run,good⟩ := finish inside (by omega) hi keep
    have gap := pow_gap (b+1)
    exact ⟨z,_,_,e.seq run,by omega,by omega,good⟩
  · have tb : t ≤ b := by
      by_cases g : b < t
      · exact False.elim (big (Nat.dvd_trans (Nat.pow_dvd_pow _ g) w))
      · omega
    obtain ⟨u,l,f,e,cl,cf,hi,fr⟩ := refresh inside ht w no (.inl tb) small prev prior
    have savedBank : Matches u (height b m) m (bank b m x) :=
      fun j hj => (fr _ (by omega)).trans (prior j hj)
    have gap := pow_gap b
    have power := Nat.two_pow_succ b
    rcases elapsed_step small x with same | ⟨hm,_,adv⟩
    · have eq : bank b m (x+1) = bank b m x := by unfold bank; rw [same]
      rw [←eq] at savedBank
      obtain ⟨z,run,good⟩ := finish inside (by omega) hi savedBank
      exact ⟨z,_,_,e.seq run,by omega,by omega,good⟩
    · obtain ⟨v,g,op,cg,bank',stable'⟩ := tick_exec hm adv savedBank
      have newHigh : High v b (height b m) (x+1) :=
        fun j l r => (stable' j l r).trans (hi j l r)
      obtain ⟨z,run,good⟩ := finish inside (by omega) newHigh bank'
      exact ⟨z,_,_,(e.seq op).seq run,by omega,by omega,good⟩

theorem fill_bank {H m : Nat} (s : State) (k : Nat) (le : k ≤ m) :
    ∃ z, Exec (H+m) (2^H) s z 0 0 ∧ z.acc = s.acc ∧
      (∀ i < k, z.mem (H+i) = s.acc) ∧ (∀ j < H, z.mem j = s.mem j) := by
  induction k with
  | zero => exact ⟨s,.idle _,rfl,by intro i hi; omega,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨v,ev,a,r,h⟩ := ih (by omega)
    have op : Exec (H+m) (2^H) v (save v (H+k)) 0 0 := .store _ (by omega)
    refine ⟨_,ev.seq op,a,?_,?_⟩
    · intro i l
      by_cases same : i = k
      · subst i; rw [saved,a]
      · exact (other _ (by omega)).trans (r _ (by omega))
    · intro j hj; exact (other _ (by omega)).trans (h _ hj)

-- Path zero uses all but leaf zero. That last leaf fills the inactive
-- bank, so setup does not need an advice string or an external node.
theorem setup (b m : Nat) (s : State) :
    ∃ z, Exec (height b m+m) (2^(height b m)) s z (2^(height b m))
      (2^(height b m)-1-height b m) ∧ Invariant b m 0 z := by
  let H := height b m
  have p := Nat.two_pow_pos H
  obtain ⟨u,e,r,_⟩ := rebuild s p (Nat.le_refl H) (Nat.le_add_right H m)
  let v : State := ⟨u.mem,⟨0,0⟩⟩
  have op : Exec (H+m) (2^H) u v 1 0 := .leaf u p
  obtain ⟨z,fill,_,bank',same⟩ := fill_bank (H:=H) v m (Nat.le_refl _)
  have ez : elapsed b m 0 = 0 := by simp [elapsed]
  have eq : bank b m 0 = initial := by unfold bank; rw [ez,Bank.run]
  refine ⟨_,(e.seq (op.seq fill)).count (by change 2^H-1+(1+0) = 2^H; omega) rfl,?_,?_⟩
  · exact fun j hj => (same j hj).trans (r _ hj)
  · rw [eq]; exact bank'

end Paths.Machine

/-! ## Optimal -/

namespace Paths.Machine
open RealTime

def cold (s : State) : State := ⟨s.mem,s.mem 0⟩

/-- An implementation is given by a state invariant. Every transition
starts with the accumulator reset to a duplicate of the first path
element, so this extra register cannot transmit data between calls. -/
structure Online (H m T U : Nat) where
  good : Nat → State → Prop
  boot : ∀ s, ∃ z l f, Exec (H+m) (2^H) s z l f ∧ good 0 z
  visible : ∀ x s, x < 2^H → good x s → View s H x
  advance : ∀ x s, x+1 < 2^H → good x s →
    ∃ z l f, Exec (H+m) (2^H) (cold s) z l f ∧ l ≤ T ∧ f ≤ U ∧ good (x+1) z

def device (b m T U : Nat) (ok : m < 2^(b+1))
    (cap : 2^(b+1) ≤ T) (hcap : 2^(b+1)-1+m ≤ U) :
    Online (height b m) m T U where
  good := Invariant b m
  boot s := by
    obtain ⟨z,e,init⟩ := setup b m s
    exact ⟨z,_,_,e,init⟩
  visible _ _ _ hs := hs.1
  advance x s inside prev := by
    have hs : Invariant b m x (cold s) := prev
    obtain ⟨z,l,f,e,cl,cf,inv⟩ := peak_step ok inside hs
    exact ⟨z,l,f,e,Nat.le_trans cl cap,Nat.le_trans cf hcap,inv⟩

def Knows (P : Node → Prop) (S : Nat) (s : State) :=
  (∀ j < S, Derives P (s.mem j)) ∧ Derives P s.acc

-- Extract a single shared log from an actual sequence of machine operations.
theorem extraction {S N s z l f} (e : Exec S N s z l f) :
    ∃ y : List Nat, y.length = l ∧ (∀ x ∈ y, x < N) ∧
      ∀ P : Node → Prop, Knows P S s →
        (∀ x ∈ y, P ⟨x,0⟩) → Knows P S z := by
  induction e with
  | idle s => exact ⟨[],rfl,by simp,fun _ h _ => h⟩
  | @leaf s x hx =>
    refine ⟨[x],rfl,by simpa,?_⟩
    exact fun _ h v => ⟨h.1,.read (v x (by simp))⟩
  | load s h =>
    exact ⟨[],rfl,by simp,fun _ ok _ => ⟨ok.1,ok.1 _ h⟩⟩
  | @store s i _ =>
    refine ⟨[],rfl,by simp,?_⟩
    intro P known _
    refine ⟨?_,known.2⟩
    intro j hj
    by_cases a : j = i
    · subst j; rw [saved]; exact known.2
    · rw [other _ a]; exact known.1 j hj
  | @merge s i a j hi l r =>
    refine ⟨[],rfl,by simp,?_⟩
    intro P known _
    have left := known.1 i hi
    have right := known.2
    rw [l] at left
    rw [r] at right
    exact ⟨known.1,Derives.join left right⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨u,cu,lu,du⟩ := ih₁
    obtain ⟨v,cv,lv,dv⟩ := ih₂
    refine ⟨u++v,by rw [List.length_append,cu,cv],?_,?_⟩
    · intro i h
      rcases List.mem_append.mp h with a|b
      · exact lu i a
      · exact lv i b
    · intro P ok use
      exact dv P (du P ok (fun i hi => use i (List.mem_append.mpr (.inl hi))))
        (fun i hi => use i (List.mem_append.mpr (.inr hi)))

theorem reachable {H m T U} (p : Online H m T U) (n : Nat) (inside : n < 2^H) :
    ∃ s, p.good n s := by
  induction n with
  | zero =>
    obtain ⟨_,_,_,_,g⟩ := p.boot ⟨fun _ => ⟨0,0⟩,⟨0,0⟩⟩
    exact ⟨_,g⟩
  | succ n ih =>
    obtain ⟨s,h⟩ := ih (by omega)
    obtain ⟨z,_,_,_,_,_,g⟩ := p.advance n s inside h
    exact ⟨z,g⟩

theorem machine_lower {k m T U : Nat} (p : Online (k+m+1) m T U) : 2^k ≤ T := by
  let H := k+m+1
  let a := 2^(k+m)
  have ap : 0 < a := Nat.two_pow_pos _
  have eq : a-1+1 = a := by omega
  have top : 2^H = a+a := Nat.two_pow_succ _
  have inside : a-1+1 < 2^(k+m+1) := by change a-1+1 < 2^H; omega
  obtain ⟨s,g⟩ := reachable p (a-1) (by omega)
  have prev := p.visible _ _ (by omega) g
  obtain ⟨z,l,f,ex,cl,_,new⟩ := p.advance _ s inside g
  have nxt := p.visible _ _ inside new
  rw [eq] at nxt
  obtain ⟨y,len,_,sim⟩ := extraction ex
  let cache := List.ofFn (fun i : Fin m => s.mem (H+i))
  let P := Supply (west (k+m)) cache y
  have init : Knows P (H+m) (cold s) := by
    have read : ∀ j < H+m, Derives P (s.mem j) := by
      intro j hj
      apply Derives.read
      by_cases lo : j < H
      · left
        apply midpoint_old
        rw [prev j lo]
        exact ⟨lo,rfl⟩
      · right; left
        apply List.mem_ofFn.mpr
        refine ⟨⟨j-H,by omega⟩,?_⟩
        change s.mem (H+(j-H)) = _
        rw [Nat.add_sub_of_le (by omega)]
    exact ⟨read,read 0 (by unfold H; omega)⟩
  have all := sim P init (fun _ h => .inr (.inr ⟨rfl,h⟩))
  have make : ∀ v, east (k+m) v → Derives P v := by
    intro v hv
    have h := midpoint_new hv
    have r : z.mem v.ht = v := by
      rw [nxt _ h.1,←h.2]
    have q := all.1 v.ht (Nat.lt_of_lt_of_le h.1 (Nat.le_add_right H m))
    rwa [r] at q
  exact Nat.le_trans (resident_lower k m cache y (by simp [cache]) make)
    (Nat.le_trans (Nat.le_of_eq len) cl)

/-- The operational minimax theorem. The forward construction simultaneously
meets the leaf threshold and the stated internal hash budget. -/
theorem sharp (b m T U : Nat) (small : m < 2^(b+1)) (cpu : 2^(b+1)-1+m ≤ U) :
    Nonempty (Online (b+1+m+1) m T U) ↔ 2^(b+1) ≤ T := by
  constructor
  · rintro ⟨p⟩; exact machine_lower p
  · intro cap; exact ⟨device b m T U small cap cpu⟩

theorem sharp14 (T : Nat) : Nonempty (Online 20 14 T 45) ↔ 32 ≤ T :=
  sharp 4 14 T 45 (by decide) (by decide)

theorem sharp15 (T : Nat) : Nonempty (Online 20 15 T 30) ↔ 16 ≤ T :=
  sharp 3 15 T 30 (by decide) (by decide)

end Paths.Machine

/-! ## Accounting -/

/-! Two shared ledgers. A leaf is charged at its address. A merge is
charged at the split between its left and right input intervals. -/
namespace Paths.Machine

inductive Paid (P : Node → Prop) (L F : List Nat) : Node → Prop
  | pre {v} : P v → Paid P L F v
  | fresh {x} : x ∈ L → Paid P L F ⟨x,0⟩
  | join {a j} : Paid P L F ⟨a,j⟩ → Paid P L F ⟨a+2^j,j⟩ →
      a+2^j ∈ F → Paid P L F ⟨a,j+1⟩

def AllPaid (P : Node → Prop) (L F : List Nat) (S : Nat) (s : State) :=
  (∀ j < S, Paid P L F (s.mem j)) ∧ Paid P L F s.acc

theorem ledger {S N s z l f} (e : Exec S N s z l f) :
    ∃ u v : List Nat, u.length = l ∧ v.length = f ∧
      ∀ (P : Node → Prop) (L F : List Nat), AllPaid P L F S s →
        u ⊆ L → v ⊆ F → AllPaid P L F S z := by
  induction e with
  | idle s => exact ⟨[],[],rfl,rfl,fun _ _ _ h _ _ => h⟩
  | @leaf s x _ =>
    refine ⟨[x],[],rfl,rfl,?_⟩
    exact fun _ _ _ h w _ => ⟨h.1,.fresh (w (by simp))⟩
  | load s h => exact ⟨[],[],rfl,rfl,fun _ _ _ ok _ _ => ⟨ok.1,ok.1 _ h⟩⟩
  | @store s i _ =>
    refine ⟨[],[],rfl,rfl,?_⟩
    intro P L F known _ _
    refine ⟨?_,known.2⟩
    intro j hj
    by_cases a : j = i
    · subst j; rw [saved]; exact known.2
    · rw [other _ a]; exact known.1 j hj
  | @merge s i a j hi l r =>
    refine ⟨[],[a+2^j],rfl,rfl,?_⟩
    intro P L F known _ mem
    have left := known.1 i hi
    have right := known.2
    rw [l] at left
    rw [r] at right
    exact ⟨known.1,Paid.join left right (mem (by simp))⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨l₁,f₁,cl₁,cf₁,d₁⟩ := ih₁
    obtain ⟨l₂,f₂,cl₂,cf₂,d₂⟩ := ih₂
    refine ⟨l₁++l₂,f₁++f₂,by rw [List.length_append,cl₁,cl₂],
      by rw [List.length_append,cf₁,cf₂],?_⟩
    intro P L F ok ml mf
    exact d₂ P L F (d₁ P L F ok
      (fun _ h => ml (List.mem_append.mpr (.inl h)))
      (fun _ h => mf (List.mem_append.mpr (.inl h))))
      (fun _ h => ml (List.mem_append.mpr (.inr h)))
      (fun _ h => mf (List.mem_append.mpr (.inr h)))

theorem paid_region {P : Node → Prop} {L F : List Nat} {v : Node}
    (d : Paid P L F v) (ex : ∀ w, P w → v.lo ≤ w.lo → w.lo < v.stop → False) :
    (∀ x, v.lo ≤ x → x < v.stop → x ∈ L) ∧ (∀ y, v.lo < y → y < v.stop → y ∈ F) := by
  induction d with
  | @pre v h =>
    have pos := Nat.two_pow_pos v.ht
    exact False.elim (ex v h (Nat.le_refl _) (by unfold Node.stop; omega))
  | @fresh x mem =>
    simp only [Node.stop,Nat.pow_zero]
    constructor
    · intro y lo hi
      rwa [show y = x by omega]
    · intro y lo hi; omega
  | @join a j _ _ mem ih₁ ih₂ =>
    simp only [Node.stop,Nat.two_pow_succ] at *
    have pos := Nat.two_pow_pos j
    obtain ⟨l,r⟩ := ih₁ (fun w hw b e => ex w hw b (by omega))
    obtain ⟨l',r'⟩ := ih₂ (fun w hw b e => ex w hw (by omega) (by omega))
    constructor
    · intro x lo hi
      by_cases s : x < a+2^j
      · exact l _ lo s
      · exact l' _ (by omega) (by omega)
    · intro y lo hi
      rcases Nat.lt_trichotomy y (a+2^j) with lt|eq|gt
      · exact r _ lo lt
      · rwa [eq]
      · exact r' _ gt (by omega)

def source (r : Nat) (c : List Node) (v : Node) : Prop := west r v ∨ v ∈ c

-- The last branch of the left half cannot use an old path entry
-- containing the pivot. Each split on this branch must be charged.
theorem pivot_log {r d a : Nat} {c : List Node} {L F : List Nat}
    (none : ¬Hit c 0 (2^r)) (eq : a+2^d = 2^r)
    (h : Paid (source r c) L F ⟨a,d⟩) :
    2^r-1 ∈ L ∧ ∀ j < d, 2^r-2^j ∈ F := by
  induction d generalizing a with
  | zero =>
    cases h with
    | pre u =>
      simp only [source,west,Node.mk.injEq] at u
      rcases u with (⟨h,_⟩ | ⟨_,h⟩) | mem
      · omega
      · simp at h; omega
      · exact False.elim (none ⟨_,mem,Nat.zero_le _,by change a < 2^r; omega⟩)
    | fresh y => exact ⟨by rwa [show 2^r-1=a by omega],by intro j hj; omega⟩
  | succ d ih =>
    have p := Nat.two_pow_pos d
    rw [Nat.two_pow_succ] at eq
    cases h with
    | pre u =>
      simp only [source,west,Node.mk.injEq] at u
      rcases u with (⟨h,_⟩ | ⟨_,h⟩) | mem
      · omega
      · rw [Nat.two_pow_succ,Nat.two_pow_succ] at h; omega
      · exact False.elim (none ⟨_,mem,Nat.zero_le _,by change a < 2^r; omega⟩)
    | join _ right mid =>
      obtain ⟨leaf,v⟩ := ih (by omega) right
      refine ⟨leaf,?_⟩
      intro j hj
      by_cases e : j = d
      · subst j; rwa [show 2^r-2^d = a+2^d by omega]
      · exact v _ (by omega)

theorem pivot_cost {r n : Nat} (le : n ≤ r) (F : List Nat)
    (all : ∀ j < n, 2^r-2^j ∈ F) : n ≤ F.length := by
  induction n generalizing F with
  | zero => omega
  | succ n ih =>
    have h := all n (by omega)
    have pos := List.length_pos_of_mem h
    have next : ∀ j < n, 2^r-2^j ∈ F.erase (2^r-2^n) := by
      intro j l
      have small := Nat.pow_lt_pow_right (a:=2) (by decide) l
      have large := Nat.pow_lt_pow_right (a:=2) (by decide) le
      exact (List.mem_erase_of_ne (by omega : 2^r-2^j ≠ 2^r-2^n)).mpr (all _ (by omega))
    have count := ih (by omega) _ next
    rw [List.length_erase_of_mem h] at count
    omega

theorem partition (F : List Nat) (a : Nat) :
    (F.filter (fun x => decide (x<a))).length +
      (F.filter (fun x => decide (a≤x))).length = F.length := by
  induction F with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.filter_cons]
    by_cases lt : x < a
    · simp [lt, Nat.not_le_of_lt lt]; omega
    · simp [lt, Nat.le_of_not_lt lt]; omega

end Paths.Machine

/-! ## Frontier -/

namespace Paths.Machine

def IntervalCosts (a j : Nat) (L F : List Nat) :=
  (∀ x, a+2^j ≤ x → x < a+2^j+2^j → x ∈ L) ∧
  (∀ x, a+2^j < x → x < a+2^j+2^j → x ∈ F)

/-- Residual cost of k+m disjoint subtrees after deleting any m of them.
One cache node can intersect at most one subtree. -/
theorem forest_cost {a k m : Nat} (c : List Node) (L F : List Nat)
    (space : c.length ≤ m)
    (ask : ∀ j < k+m, Hit c (a+2^j) (a+2^j+2^j) ∨ IntervalCosts a j L F) :
    2^k-1 ≤ L.length ∧ 2^k-1-k ≤ F.length := by
  induction m generalizing c with
  | zero =>
    have nil : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst c
    simp [Hit] at ask
    let endpoints := (List.range k).map (fun i => a+2^i)
    have hl : 2^k-1 ≤ L.length := by
      apply log_length (l:=a+1)
      intro x lx ux
      obtain ⟨j,hj,b,e⟩ := dyadic_cover (a:=a) (h:=k) (x:=x) (by omega) (by omega)
      exact (ask j hj).1 x b e
    have hf : 2^k-1 ≤ (endpoints++F).length := by
      apply log_length (l:=a+1)
      intro x lx ux
      obtain ⟨j,hj,b,e⟩ := dyadic_cover (a:=a) (h:=k) (x:=x) (by omega) (by omega)
      apply List.mem_append.mpr
      by_cases eq : a+2^j = x
      · exact .inl (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,eq⟩)
      · exact .inr ((ask j hj).2 _ (by omega) e)
    simp only [List.length_append,endpoints,List.length_map,List.length_range] at hf
    exact ⟨hl,by omega⟩
  | succ m ih =>
    rcases ask (k+m) (by omega) with ⟨w,hw,b,_⟩ | ⟨all,inner⟩
    · apply ih (c.erase w)
      · rw [List.length_erase_of_mem hw]; omega
      · intro j hj
        rcases ask j (by omega) with ⟨v,hv,u,l⟩|both
        · have hi := Nat.pow_le_pow_right (n:=2) (by decide) (show j+1 ≤ k+m by omega)
          rw [Nat.two_pow_succ] at hi
          have ne : v ≠ w := by intro eq; subst v; omega
          exact .inl ⟨v,(List.mem_erase_of_ne ne).mpr hv,u,l⟩
        · exact .inr both
    · have hi := Nat.pow_le_pow_right (n:=2) (by decide) (show k ≤ k+m by omega)
      have hl := log_length all
      have hf : 2^(k+m)-1 ≤ F.length := by
        apply log_length (l:=a+2^(k+m)+1)
        intro x l r; apply inner <;> omega
      omega

def Pairs (k m l f : Nat) : Prop :=
  (2^k ≤ l ∧ 2^k-1+m ≤ f) ∨
  (0 < m ∧ 2^(k+1)-1 ≤ l ∧ 2^(k+1)-1-(k+1) ≤ f)

theorem cut_cost {k m : Nat} (c : List Node) (L F : List Nat) (sp : c.length ≤ m)
    (makes : ∀ v, east (k+m) v → Paid (source (k+m) c) L F v) :
    Pairs k m L.length F.length := by
  let r := k+m
  let a := 2^r
  let L' := L.filter (fun v => decide (a≤v))
  let F' := F.filter (fun v => decide (a≤v))
  have sides : ∀ j < k+m, Hit c (a+2^j) (a+2^j+2^j) ∨ IntervalCosts a j L' F' := by
    intro j hj
    by_cases hit : Hit c (a+2^j) (a+2^j+2^j)
    · exact .inl hit
    right
    have pos := Nat.two_pow_pos j
    have out := makes ⟨a+2^j,j⟩ (.inr ⟨hj,rfl⟩)
    have exc : ∀ w, source r c w → a+2^j ≤ w.lo → w.lo < a+2^j+2^j → False := by
      rintro v ((eq|⟨_,e⟩)|mem) l u
      · subst v
        change a+2^j ≤ a at l; omega
      · change v.lo + 2^(v.ht+1) = a at e
        have big := Nat.two_pow_pos (v.ht+1); omega
      · exact hit ⟨_,mem,l,u⟩
    obtain ⟨bl,bf⟩ := paid_region out exc
    exact ⟨fun x l h => List.mem_filter.mpr ⟨bl _ l h,decide_eq_true (by omega)⟩,
      fun x l h => List.mem_filter.mpr ⟨bf _ l h,decide_eq_true (by omega)⟩⟩
  by_cases left : Hit c 0 a
  · obtain ⟨v,hv,_,less⟩ := left
    have pos := List.length_pos_of_mem hv
    have rest : (c.erase v).length ≤ m-1 := by rw [List.length_erase_of_mem hv]; omega
    have sub : ∀ j < k+1+(m-1), Hit (c.erase v) (a+2^j) (a+2^j+2^j) ∨
        IntervalCosts a j L' F' := by
      intro j hj
      rcases sides j (by omega) with ⟨w,hw,l,u⟩|ok
      · have ne : w ≠ v := by intro e; subst w; omega
        exact .inl ⟨w,(List.mem_erase_of_ne ne).mpr hw,l,u⟩
      · exact .inr ok
    obtain ⟨l,f⟩ := forest_cost (k:=k+1) _ _ _ rest sub
    exact .inr ⟨by omega,Nat.le_trans l (List.length_filter_le _ _),
      Nat.le_trans f (List.length_filter_le _ _)⟩
  · obtain ⟨l,f⟩ := forest_cost (k:=k) _ _ _ sp sides
    have h := makes ⟨0,r⟩ (.inl rfl)
    obtain ⟨lx,fx⟩ := pivot_log left (Nat.zero_add _) h
    have pos : 0 < a := Nat.two_pow_pos _
    have lp : 0 < (L.filter (fun v => decide (v<a))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨lx,decide_eq_true (show a-1<a by omega)⟩)
    have fp : k+m ≤ (F.filter (fun v => decide (v<a))).length := by
      apply pivot_cost (r:=r) (Nat.le_refl _)
      intro j hj
      have hp := Nat.two_pow_pos j
      exact List.mem_filter.mpr ⟨fx _ hj,decide_eq_true (show a-2^j<a by omega)⟩
    have sl := partition L a
    have sf := partition F a
    unfold L' at l
    unfold F' at f
    exact .inl ⟨by omega,by omega⟩

theorem cut_actual {k m l f : Nat} {s z : State}
    (prev : View s (k+m+1) (2^(k+m)-1))
    (nxt : View z (k+m+1) (2^(k+m)))
    (ex : Exec (k+m+1+m) (2^(k+m+1)) (cold s) z l f) :
    Pairs k m l f := by
  let H := k+m+1
  obtain ⟨L,F,lenL,lenF,sim⟩ := ledger ex
  let c := List.ofFn (fun i : Fin m => s.mem (H+i))
  let P := source (k+m) c
  have init : AllPaid P L F (H+m) (cold s) := by
    have read : ∀ j < H+m, Paid P L F (s.mem j) := by
      intro j hj
      apply Paid.pre
      by_cases lo : j < H
      · left
        apply midpoint_old
        rw [prev j lo]
        exact ⟨lo,rfl⟩
      · right
        apply List.mem_ofFn.mpr
        refine ⟨⟨j-H,by omega⟩,?_⟩
        change s.mem (H+(j-H)) = _
        rw [Nat.add_sub_of_le (by omega)]
    exact ⟨read,read 0 (by unfold H; omega)⟩
  have all := sim P L F init (fun _ h => h) (fun _ h => h)
  have make : ∀ v, east (k+m) v → Paid P L F v := by
    intro v hv
    have h := midpoint_new hv
    have r : z.mem v.ht = v := by rw [nxt _ h.1,←h.2]
    have q := all.1 v.ht (Nat.lt_of_lt_of_le h.1 (Nat.le_add_right H m))
    rwa [r] at q
  rw [←lenL,←lenF]
  exact cut_cost (k:=k) (m:=m) c L F (by simp [c]) make


theorem midpoint_bill {k m T U : Nat} (p : Online (k+m+1) m T U) :
    ∃ l f, l ≤ T ∧ f ≤ U ∧ Pairs k m l f := by
  let a := 2^(k+m)
  have ap : 0 < a := Nat.two_pow_pos _
  have eq : a-1+1 = a := by omega
  have top : 2^(k+m+1) = a+a := Nat.two_pow_succ _
  have inside : a-1+1 < 2^(k+m+1) := by omega
  obtain ⟨s,g⟩ := reachable p (a-1) (by omega)
  obtain ⟨z,l,f,ex,cl,cf,new⟩ := p.advance _ s inside g
  have nxt := p.visible _ _ inside new
  rw [eq] at nxt
  exact ⟨l,f,cl,cf,cut_actual (p.visible _ _ (by omega) g) nxt ex⟩

theorem pareto {k m l f : Nat} (pos : 0 < k)
    (bill : Pairs k m l f) (budget : l ≤ 2^k) : 2^k-1+m ≤ f := by
  have gap := pow_gap k
  unfold Pairs at bill
  rw [Nat.two_pow_succ] at bill
  omega

theorem exact_pair {k m : Nat} (pos : 0 < k) (small : m < 2^k)
    (U : Nat) : Nonempty (Online (k+m+1) m (2^k) U) ↔ 2^k-1+m ≤ U := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨l,f,le,fe,bill⟩ := midpoint_bill p
    exact Nat.le_trans (pareto pos bill le) fe
  · intro bound
    cases k with
    | zero => omega
    | succ b => exact ⟨device b m _ _ small (Nat.le_refl _) bound⟩

theorem exact_box {k m : Nat} (pos : 0 < k) (low : k+m+1 ≤ 2^k) (T U : Nat) :
    Nonempty (Online (k+m+1) m T U) ↔ 2^k ≤ T ∧ 2^k-1+m ≤ U := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨l,f,le,fe,bill⟩ := midpoint_bill p
    unfold Pairs at bill; rw [Nat.two_pow_succ] at bill; omega
  · rintro ⟨l,f⟩
    cases k with
    | zero => omega
    | succ b => exact ⟨device b m T U (by omega) l f⟩

-- Weights are (a+c) for leaves, c for internal hashes.
def price (a c l f : Nat) := a*l+c*(l+f)

theorem bill_price {k m l f : Nat} (small : m < 2^k) (bill : Pairs k m l f) (a c : Nat) :
    price a c (2^k) (2^k-1+m) ≤ price a c l f := by
  have gap := pow_gap k
  unfold Pairs at bill
  rw [Nat.two_pow_succ] at bill
  have le : 2^k ≤ l := by omega
  have both : 2^k+(2^k-1+m) ≤ l+f := by omega
  exact Nat.add_le_add (Nat.mul_le_mul_left a le) (Nat.mul_le_mul_left c both)

-- Weighted traversal permits a different split of the budget at each update.
structure Weighted (H m a c B : Nat) where
  good : Nat → State → Prop
  boot : ∀ s, ∃ z l f, Exec (H+m) (2^H) s z l f ∧ good 0 z
  visible : ∀ x s, x < 2^H → good x s → View s H x
  step : ∀ x s, x+1 < 2^H → good x s →
    ∃ z l f, Exec (H+m) (2^H) (cold s) z l f ∧ price a c l f ≤ B ∧ good (x+1) z

theorem weighted_optimum {k m : Nat} (pos : 0 < k) (small : m < 2^k) (a c B : Nat) :
    Nonempty (Weighted (k+m+1) m a c B) ↔ price a c (2^k) (2^k-1+m) ≤ B := by
  constructor
  · rintro ⟨p⟩
    have exists_good : ∀ i < 2^(k+m+1), ∃ s, p.good i s := by
      intro i inside
      induction i with
      | zero =>
        obtain ⟨_,_,_,_,g⟩ := p.boot ⟨fun _ => ⟨0,0⟩,⟨0,0⟩⟩
        exact ⟨_,g⟩
      | succ n ih =>
        obtain ⟨s,h⟩ := ih (by omega)
        obtain ⟨z,_,_,_,_,g⟩ := p.step n s inside h
        exact ⟨z,g⟩
    let pivot := 2^(k+m)
    have ap : 0 < pivot := Nat.two_pow_pos _
    have eq : pivot-1+1 = pivot := by omega
    have top : 2^(k+m+1) = pivot+pivot := Nat.two_pow_succ _
    have inside : pivot-1+1 < 2^(k+m+1) := by omega
    obtain ⟨s,g⟩ := exists_good (pivot-1) (by omega)
    obtain ⟨z,l,f,ex,cap,new⟩ := p.step _ s inside g
    have nxt := p.visible _ _ inside new
    rw [eq] at nxt
    exact Nat.le_trans (bill_price small (cut_actual (p.visible _ _ (by omega) g) nxt ex) a c) cap
  · intro cap
    obtain ⟨p⟩ := (exact_pair pos small (2^k-1+m)).mpr (Nat.le_refl _)
    refine ⟨⟨p.good,p.boot,p.visible,?_⟩⟩
    intro x s inside prior
    obtain ⟨z,l,f,ex,cl,cf,last⟩ := p.advance x s inside prior
    exact ⟨z,l,f,ex,Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ cl)
      (Nat.mul_le_mul_left _ (Nat.add_le_add cl cf))) cap,last⟩

end Paths.Machine

/-! ## Strict -/

/-! Strict overwriting. The accumulator is now an alias of a path cell.
A phase chooses that cell d and may address only cells below d.
The remaining cells must be preserved. -/
namespace Paths.Machine

def pack (d : Nat) (s : State) : Slots Node := (save s d).mem
def aliasAt (g : Slots Node) (d : Nat) : State := ⟨g,g d⟩

theorem pack_alias (d : Nat) (g : Slots Node) : pack d (aliasAt g d) = g := by
  funext i
  by_cases e : i=d
  · subst i; exact saved _ _
  · exact other _ e

theorem Exec.frame {S N s z l f} (e : Exec S N s z l f) : Frame S s z := by
  induction e with
  | store s h => exact fun _ hi => other _ (by omega)
  | seq _ _ left right => exact fun i hi => (right i hi).trans (left i hi)
  | _ => exact fun _ _ => rfl

inductive Strict (H : Nat) : Slots Node → Slots Node → Nat → Nat → Prop
  | idle (g) : Strict H g g 0 0
  | phase {d s z l f} : d < H → Exec d (2^H) s z l f →
      Strict H (pack d s) (pack d z) l f
  | seq {s u z l₁ l₂ f₁ f₂} : Strict H s u l₁ f₁ → Strict H u z l₂ f₂ →
      Strict H s z (l₁+l₂) (f₁+f₂)

def Shows (g : Slots Node) (k x : Nat) := ∀ i < k, g i = ⟨sib x i,i⟩

theorem strict_rebuild (g : Slots Node) {H x d : Nat} (hx : x < 2^H) (le : d ≤ H) :
    ∃ z, Strict H g z (2^d-1) (2^d-1-d) ∧ Shows z d x ∧ ∀ j, d ≤ j → z j = g j := by
  induction d generalizing g with
  | zero => exact ⟨g,.idle _,by intro j hj; omega,fun _ _ => rfl⟩
  | succ d ih =>
    obtain ⟨u,e,r,f⟩ := root (aliasAt g d) (Nat.le_refl d) (sibling_fits hx le)
    have first := Strict.phase le e
    rw [pack_alias] at first
    obtain ⟨z,op,low,high⟩ := ih (pack d u) (by omega)
    have h := first.seq op
    have gap := pow_gap d
    rw [show 2^d+(2^d-1) = 2^(d+1)-1 by rw [Nat.two_pow_succ]; omega,
        show 2^d-1+(2^d-1-d) = 2^(d+1)-1-(d+1) by rw [Nat.two_pow_succ]; omega] at h
    refine ⟨z,h,?_,?_⟩
    · intro j hj
      by_cases same : j=d
      · subst j; rw [high d (by omega)]; exact (saved _ _).trans r
      · exact low j (by omega)
    · intro j hj
      rw [high j (by omega)]
      exact (other _ (by omega : j ≠ d)).trans (f _ (by omega))

theorem strict_step {H x t : Nat} {g : Slots Node}
    (inside : x+1 < 2^H) (prev : Shows g H x) (ht : t < H)
    (w : 2^t ∣ x+1) (no : ¬2^(t+1) ∣ x+1) :
    ∃ z, Strict H g z (2^t) (2^t-1) ∧ Shows z H (x+1) := by
  have old : View (aliasAt g t) H x := prev
  have first := Strict.phase ht (fold_exec (by omega) (Nat.le_refl t) old (by omega) w)
  rw [pack_alias] at first
  let u : State := ⟨g,⟨x+1-2^t,t⟩⟩
  obtain ⟨z,op,low,high⟩ := strict_rebuild (pack t u) inside (Nat.le_of_lt ht)
  have h := first.seq op
  have gap := pow_gap t
  rw [show 1+(2^t-1)=2^t by omega,show t+(2^t-1-t)=2^t-1 by omega] at h
  refine ⟨z,h,?_⟩
  intro j hj
  rcases Nat.lt_trichotomy j t with lt|eq|gt
  · exact low _ lt
  · subst j
    rw [high _ (by omega),pack,saved]
    have p := sib_left w no
    change Node.mk (x+1-2^t) t = _
    congr 1; omega
  · rw [high _ (by omega),pack,other _ (by omega),regular no gt]
    exact prev _ hj

theorem strict_ledger {H g z l f} (e : Strict H g z l f) :
    ∃ u v : List Nat, u.length = l ∧ v.length = f ∧
      ∀ (P : Node → Prop) (L F : List Nat), (∀ j < H, Paid P L F (g j)) →
        u ⊆ L → v ⊆ F → ∀ j < H, Paid P L F (z j) := by
  induction e with
  | idle g => exact ⟨[],[],rfl,rfl,fun _ _ _ h _ _ => h⟩
  | @phase d s z _ _ dh ex =>
    obtain ⟨u,v,cl,cf,use⟩ := ledger ex
    refine ⟨u,v,cl,cf,?_⟩
    intro P L F old hl hf
    have op : AllPaid P L F d s := by
      constructor
      · intro j hj
        have r := old j (by omega)
        rwa [pack,other _ (by omega)] at r
      · have r := old d dh
        rwa [pack,saved] at r
    have got := use P L F op hl hf
    intro j hj
    rcases Nat.lt_trichotomy j d with lt|eq|gt
    · rw [pack,other _ (by omega)]; exact got.1 _ lt
    · subst j; rw [pack,saved]; exact got.2
    · have r := old j hj
      rw [pack,other _ (by omega),ex.frame _ (by omega)]
      rwa [pack,other _ (by omega)] at r
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨l₁,f₁,cl₁,cf₁,d₁⟩ := ih₁
    obtain ⟨l₂,f₂,cl₂,cf₂,d₂⟩ := ih₂
    refine ⟨l₁++l₂,f₁++f₂,by rw [List.length_append,cl₁,cl₂],
      by rw [List.length_append,cf₁,cf₂],?_⟩
    intro P L F ok ml mf
    exact d₂ P L F (d₁ P L F ok
      (fun _ h => ml (List.mem_append.mpr (.inl h)))
      (fun _ h => mf (List.mem_append.mpr (.inl h))))
      (fun _ h => ml (List.mem_append.mpr (.inr h)))
      (fun _ h => mf (List.mem_append.mpr (.inr h)))

end Paths.Machine

/-! ## Local -/

namespace Paths.Machine
theorem old_ne_end {H x : Nat} {v : Node} (hv : path H x v) : v.stop ≠ x+1 := by
  intro endAt
  let j := v.ht
  have e : sib x j + 2^j = x+1 := by rw [←hv.2]; exact endAt
  have d : 2^j ∣ sib x j := by
    unfold sib
    simp only
    split <;> exact Nat.dvd_mul_left _ _
  have w : 2^j ∣ x+1 := by rw [←e]; exact Nat.dvd_add d (Nat.dvd_refl _)
  by_cases hi : 2^(j+1) ∣ x+1
  · have s := sib_prev hi
    rw [Nat.two_pow_succ] at s
    have h := Nat.two_pow_pos j; omega
  · have r := Nat.mul_div_cancel' w
    have p := odddiv w hi
    rw [Nat.succ_div,ite_eq_left w] at r p
    have z : x/2^j%2 = 0 := by omega
    have l : sib x j = x+1 := by
      simp only [sib, z, ↓reduceIte]
      rw [Nat.mul_comm]
      exact r
    have h := Nat.two_pow_pos j; omega

theorem old_away {H x t : Nat} {v : Node} (hv : path H x v)
    (w : 2^t ∣ x+1) (lt : x+1 < v.lo) : x+1+2^t ≤ v.lo := by
  by_cases h : v.ht < t
  · have z := sib_prev (Nat.dvd_trans (Nat.pow_dvd_pow 2 h) w)
    rw [←hv.2] at z
    have hpos := Nat.two_pow_pos v.ht
    omega
  · have div : 2^t ∣ v.lo := by
      rw [hv.2]
      apply Nat.dvd_trans (Nat.pow_dvd_pow 2 (show t ≤ v.ht by omega))
      unfold sib; simp only; split <;> exact Nat.dvd_mul_left _ _
    have lim := Nat.le_of_dvd (by omega : 0 < v.lo-(x+1)) (Nat.dvd_sub div w)
    omega

theorem spine {H x a d : Nat} {L F : List Nat} (eq : a+2^d=x+1)
    (p : Paid (path H x) L F ⟨a,d⟩) :
    x ∈ L ∧ ∀ j < d, x+1-2^j ∈ F := by
  induction d generalizing a with
  | zero =>
    cases p with
    | pre h => exact False.elim (old_ne_end h eq)
    | fresh h => exact ⟨by rwa [show x=a by omega],by intro j hj; omega⟩
  | succ d ih =>
    cases p with
    | pre h => exact False.elim (old_ne_end h eq)
    | join _ r h =>
      rw [Nat.two_pow_succ] at eq
      obtain ⟨l,f⟩ := ih (by omega) r
      refine ⟨l,?_⟩
      intro j hj
      by_cases same : j=d
      · subst j; rwa [show x+1-2^d=a+2^d by omega]
      · exact f _ (by omega)

theorem spine_count {n t : Nat} (big : 2^t ≤ n) (F : List Nat)
    (all : ∀ j < t, n-2^j ∈ F) : t ≤ F.length := by
  induction t generalizing F with
  | zero => omega
  | succ t ih =>
    have h := all t (by omega)
    have pos := List.length_pos_of_mem h
    have a := Nat.pow_lt_pow_right (a:=2) (by decide) (Nat.lt_succ_self t)
    have next : ∀ j < t, n-2^j ∈ F.erase (n-2^t) := by
      intro j l
      have small := Nat.pow_lt_pow_right (a:=2) (by decide) l
      exact (List.mem_erase_of_ne (by omega : n-2^j ≠ n-2^t)).mpr (all _ (by omega))
    have count := ih (by omega) _ next
    rw [List.length_erase_of_mem h] at count; omega

theorem path_bound {H x t : Nat} {L F : List Nat} (ht : t < H)
    (w : 2^t ∣ x+1) (no : ¬2^(t+1) ∣ x+1)
    (make : ∀ j < H, Paid (path H x) L F ⟨sib (x+1) j,j⟩) :
    2^t ≤ L.length ∧ 2^t-1 ≤ F.length := by
  have le := Nat.le_of_dvd (Nat.succ_pos x) w
  obtain ⟨pivot,cuts⟩ := spine (sib_left w no) (make t ht)
  let a := x+1
  let L' := L.filter (fun v => decide (a≤v))
  let F' := F.filter (fun v => decide (a≤v))
  have sides : ∀ j < t+0, Hit [] (a+2^j) (a+2^j+2^j) ∨ IntervalCosts a j L' F' := by
    intro j hj
    right
    have out := make j (by omega)
    rw [sib_right (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : j+1 ≤ t)) w)] at out
    have pos := Nat.two_pow_pos j
    have small := Nat.pow_le_pow_right (n:=2) (by decide) (show j+1 ≤ t by omega)
    rw [Nat.two_pow_succ] at small
    have exc : ∀ v, path H x v → a+2^j ≤ v.lo → v.lo < a+2^j+2^j → False := by
      intro v h b e
      have l := old_away h w (by omega)
      omega
    obtain ⟨bl,bf⟩ := paid_region out exc
    exact ⟨fun y l r => List.mem_filter.mpr ⟨bl _ l r,decide_eq_true (by omega)⟩,
      fun y l r => List.mem_filter.mpr ⟨bf _ l r,decide_eq_true (by omega)⟩⟩
  obtain ⟨cl,cf⟩ := forest_cost (k:=t) (m:=0) _ _ _ (by simp) sides
  have left : 0 < (L.filter (fun v => decide (v<a))).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨pivot,decide_eq_true (show x<a by omega)⟩)
  have right : t ≤ (F.filter (fun v => decide (v<a))).length := by
    apply spine_count le
    intro j hj
    have hp := Nat.two_pow_pos j
    exact List.mem_filter.mpr ⟨cuts _ hj,decide_eq_true (show a-2^j<a by omega)⟩
  have sl := partition L a
  have sf := partition F a
  unfold L' at cl
  unfold F' at cf
  constructor <;> omega

theorem strict_lower {H x t l f : Nat} {g z : Slots Node}
    (prev : Shows g H x) (nxt : Shows z H (x+1)) (ht : t < H)
    (w : 2^t ∣ x+1) (no : ¬2^(t+1) ∣ x+1) (op : Strict H g z l f) :
    2^t ≤ l ∧ 2^t-1 ≤ f := by
  obtain ⟨L,F,ll,lf,sim⟩ := strict_ledger op
  have make : ∀ j < H, Paid (path H x) L F ⟨sib (x+1) j,j⟩ := by
    have old : ∀ j < H, Paid (path H x) L F (g j) := by
      intro j hj; rw [prev j hj]; exact .pre ⟨hj,rfl⟩
    intro j hj
    rw [←nxt j hj]
    exact sim _ _ _ old (fun _ h => h) (fun _ h => h) j hj
  have costs := path_bound ht w no make
  omega

theorem strict_optimum {H x t : Nat} {g : Slots Node}
    (inside : x+1 < 2^H) (prev : Shows g H x) (ht : t < H)
    (w : 2^t ∣ x+1) (no : ¬2^(t+1) ∣ x+1) (T U : Nat) :
    (∃ z l f, Strict H g z l f ∧ Shows z H (x+1) ∧ l ≤ T ∧ f ≤ U) ↔
    2^t ≤ T ∧ 2^t-1 ≤ U := by
  constructor
  · rintro ⟨z,l,f,op,nxt,cl,cf⟩
    have h := strict_lower prev nxt ht w no op
    omega
  · rintro ⟨a,b⟩
    obtain ⟨z,op,h⟩ := strict_step inside prev ht w no
    exact ⟨_,_,_,op,h,a,b⟩

end Paths.Machine

/-! ## Totals -/

namespace Paths.Machine
-- Largest power of two dividing n in the range of interest.
def weight : Nat → Nat → Nat
  | 0, _ => 1
  | h+1,n => if n%2 = 0 then 2 * weight h (n/2) else 1

theorem weight_val {t H n : Nat} (lt : t < H) (d : 2^t ∣ n) (nd : ¬2^(t+1) ∣ n) :
    weight H n = 2^t := by
  induction H generalizing n t with
  | zero => omega
  | succ h ih =>
    cases t with
    | zero =>
      have nn : ¬ n%2=0 := fun e => nd (Nat.dvd_iff_mod_eq_zero.mpr e)
      simp [weight,nn]
    | succ t =>
      have e : 2 ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ t+1 by omega)) d
      have div : 2^t ∣ n/2 := by
        obtain ⟨v,hv⟩ := d
        rw [Nat.pow_succ,Nat.mul_right_comm] at hv
        exact ⟨v,by omega⟩
      have no : ¬2^(t+1) ∣ n/2 := by
        rintro ⟨v,hv⟩
        apply nd
        refine ⟨v,?_⟩
        rw [Nat.pow_succ,Nat.mul_right_comm,←hv,Nat.mul_comm,Nat.mul_div_cancel' e]
      rw [weight,ite_eq_left (Nat.mod_eq_zero_of_dvd e),ih (by omega) div no,
        Nat.pow_succ,Nat.mul_comm]

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f (n+1)

theorem pair_sum (h r : Nat) :
    total (weight (h+1)) (2*r+1) = r+1 + 2*total (weight h) r := by
  induction r with
  | zero => simp [total,weight]
  | succ r ih =>
    rw [show 2*(r+1)+1=2*r+1+1+1 by omega, total,total,ih,total]
    have even : weight (h+1) (2*r+1+1) = 2*weight h (r+1) := by
      rw [weight,ite_eq_left (by omega : (2*r+1+1)%2=0),show (2*r+1+1)/2 = r+1 by omega]
    have odd : weight (h+1) (2*r+1+1+1) = 1 := by
      rw [weight,ite_eq_right (by omega : ¬(2*r+1+1+1)%2=0)]
    rw [even,odd]
    omega

/-- Excluding initialization, 2^(h+1)-1 transitions each have their
own simultaneous optimum. This sums the per-transition leaf costs. -/
theorem strict_total (h : Nat) :
    total (weight (h+1)) (2^(h+1)-1) = (h+1)*2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have p := Nat.two_pow_pos (h+1)
    rw [show 2^(h+1+1)-1=2*(2^(h+1)-1)+1 by rw [Nat.two_pow_succ]; omega, pair_sum,ih]
    rw [Nat.sub_add_cancel p, Nat.add_mul (h+1) 1,Nat.one_mul, Nat.pow_succ,
      ←Nat.mul_assoc, Nat.mul_comm 2 (h+1), Nat.mul_assoc, Nat.mul_comm 2 (2^h)]
    omega

theorem strict_hash_total (h : Nat) :
    total (fun n => weight (h+1) n - 1) (2^(h+1)-1) + (2^(h+1)-1) = (h+1)*2^h := by
  have pos : ∀ d v, 0 < weight d v := by
    intro d
    induction d with
    | zero => intro v; exact Nat.zero_lt_one
    | succ d ih =>
      intro v; rw [weight]; split <;> have p := ih (v/2) <;> omega
  rw [←strict_total]
  generalize 2^(h+1)-1 = j
  induction j with
  | zero => rfl
  | succ j ih =>
    have p := pos (h+1) (j+1)
    rw [total,total]
    omega

end Paths.Machine

/-! ## Calendar -/

namespace Paths.Clock

/-- A single ascending scan. r is a block number, u the current input.
The pair returned is the selected lane and the chunk index. -/
def scan (m r : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0,i,u => (i,u)
  | fuel+1,i,u =>
    if u < bypass m i then
      scan m r fuel (i+1) (u + (r / size i % 2) * bypass m i)
    else (i,u-bypass m i)

def choose (m r q : Nat) : Nat × Nat := scan m r m 0 (r%2*m+q)

theorem block_div {m q : Nat} (hq : q < m) (r i : Nat) :
    (m*r+q) / period m i = r / size i := by
  unfold period
  rw [←Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hq, Nat.zero_add]

theorem pos0 {m q : Nat} (hq : q < m) (r : Nat) :
    pos m (m*r+q) 0 = r%2*m+q := by
  have e := Nat.mod_add_div (m*r+q) (period m 0)
  rw [block_div hq] at e
  have decomp : m*r = m*(r%2) + m*2*(r/2) := by
    rw [Nat.mul_assoc, ←Nat.mul_add, Nat.mod_add_div]
  change (m*r+q)%(m*2)+m*2*(r/2) = m*r+q at e
  change (m*r+q)%(m*2)=_
  rw [Nat.mul_comm (r%2)]
  omega

theorem scan_correct {m r q fuel i a : Nat} (hq : q < m)
    (sel : Chosen m (m*r+q) a) (lo : i ≤ a) (hi : a < i+fuel) :
    scan m r fuel i (pos m (m*r+q) i) = (a,progress m (m*r+q) a) := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [scan]
    by_cases e : i = a
    · subst i; rw [ite_eq_right (Nat.not_lt_of_le sel.2)]; rfl
    · have less := sel.1 i (by omega)
      rw [ite_eq_left less]
      have nxt := ih (i:=i+1) (by omega) (by omega)
      conv at nxt => lhs; arg 5; rw [pos,Nat.min_eq_left (Nat.le_of_lt less),block_div hq]
      exact nxt

theorem choose_correct {m q : Nat} (hq : q < m) (r : Nat) :
    choose m r q = (select m (m*r+q), progress m (m*r+q) (select m (m*r+q))) := by
  obtain ⟨l,s⟩ := select_spec (m:=m) (by omega) (m*r+q)
  unfold choose
  rw [←pos0 hq]
  exact scan_correct hq s (Nat.zero_le _) (by omega)

theorem bounded_input {m i : Nat} (hi : i < m) (t : Nat) :
    pos m t i ≤ 2^m := by
  apply Nat.le_trans (pos_le (m:=m) (by omega) t i)
  have le : m-i ≤ 2^(m-i-1) := by
    have low := Machine.pow_gap (m-i-1)
    omega
  have mx := Nat.mul_le_mul_right (size i) le
  unfold size at mx
  rw [←Nat.pow_add,show m-i-1+(i+1) = m by omega] at mx
  exact mx

theorem in_block {b m x : Nat} (on : 0 < (x+1)%2^(b+1))
    (hi : (x+1)%2^(b+1) ≤ m) :
    RealTime.elapsed b m x = m*((x+1)/2^(b+1)) + ((x+1)%2^(b+1)-1) ∧
    RealTime.elapsed b m (x+1) = RealTime.elapsed b m x + 1 := by
  have no : ¬ 2^(b+1) ∣ x+1 := fun d => Nat.ne_of_gt on (Nat.mod_eq_zero_of_dvd d)
  have e := Nat.mod_add_div x (2^(b+1))
  have f := Nat.mod_add_div (x+1) (2^(b+1))
  have same : (x+1)/2^(b+1) = x/2^(b+1) := by
    rw [Nat.succ_div,ite_eq_right no,Nat.add_zero]
  rw [same] at f
  unfold RealTime.elapsed
  rw [same,Nat.mul_comm m (x/2^(b+1))]
  omega

end Paths.Clock

/-! ## Interpretation -/

/-! The symbolic machine refines a sequence of instructions on arbitrary
values. Neither the instructions nor their control flow depend on values. -/
namespace Paths.Machine

inductive Instr
  | eval (a : Nat)
  | load (i : Nat)
  | store (i : Nat)
  | hash (i a j : Nat)

def safe (S N : Nat) : Instr → Prop
  | .eval a => a < N
  | .load i | .store i | .hash i _ _ => i < S

def leafCharge : Instr → Nat
  | .eval _ => 1
  | _ => 0
def mergeCharge : Instr → Nat
  | .hash _ _ _ => 1
  | _ => 0

structure DataState (α : Type) where
  mem : Slots α
  acc : α

variable {α : Type}

def label (L : Labels α) (v : Node) := L.val v.lo v.ht
def eraseTags (L : Labels α) (s : State) : DataState α :=
  ⟨fun i => label L (s.mem i), label L s.acc⟩

def act (L : Labels α) (z : DataState α) : Instr → DataState α
  | .eval x => ⟨z.mem,L.val x 0⟩
  | .load i => ⟨z.mem,z.mem i⟩
  | .store i => ⟨fun j => if j=i then z.acc else z.mem j,z.acc⟩
  | .hash i a j => ⟨z.mem,L.merge a j (z.mem i) z.acc⟩

/-- Quantifier order places the instruction trace before the choice
of a digest type, input tree, or compression law. -/
theorem trace_independent {S N s z l f} (e : Exec S N s z l f) :
    ∃ code : List Instr, (∀ op ∈ code, safe S N op) ∧
      (code.map leafCharge).sum = l ∧ (code.map mergeCharge).sum = f ∧
      ∀ (α : Type) (L : Labels α),
        code.foldl (act L) (eraseTags L s) = eraseTags L z := by
  induction e with
  | idle s => exact ⟨[],by simp, rfl, rfl,fun _ _ => rfl⟩
  | @leaf s a ha =>
    exact ⟨[.eval a],by simpa [safe],rfl,rfl,fun _ _ => rfl⟩
  | @load s i hi =>
    exact ⟨[.load i],by simpa [safe],rfl,rfl,fun _ _ => rfl⟩
  | @store s i hi =>
    refine ⟨[.store i],by simpa [safe],rfl,rfl,?_⟩
    intro α L
    simp only [List.foldl_cons,List.foldl_nil,act,eraseTags,save]
    congr 1
    funext j
    by_cases same : j=i <;> simp [same]
  | @merge s i a j hi l r =>
    refine ⟨[.hash i a j],by simpa [safe],rfl,rfl,?_⟩
    intro α L
    simp only [List.foldl_cons,List.foldl_nil,act,eraseTags,l,r,label,L.law]
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨u,au,lu,fu,eu⟩ := ih₁
    obtain ⟨v,av,lv,fv,ev⟩ := ih₂
    refine ⟨u++v,?_,by simp [lu,lv],by simp [fu,fv],?_⟩
    · intro op mem
      rcases List.mem_append.mp mem with h|h
      · exact au _ h
      · exact av _ h
    · intro α L
      rw [List.foldl_append,eu,ev]

-- Every abstract sequence of leaves and every address-aware binary
-- operation induce a label algebra, without any cryptographic hypothesis.
def tree (leaf : Nat → α) (hash : Nat → Nat → α → α → α) (a : Nat) : Nat → α
  | 0 => leaf a
  | j+1 => hash a j (tree leaf hash a j) (tree leaf hash (a+2^j) j)

def algebra (leaf : Nat → α) (hash : Nat → Nat → α → α → α) : Labels α :=
  ⟨tree leaf hash,hash,fun _ _ => rfl⟩

end Paths.Machine

/-! ## Credit -/

/-! Streaming lower bound. Give each cache node B credits, and each
fresh leaf one credit. Predicates isolate disjoint sources of credit. -/
namespace Paths.Flow

abbrev Made (c : List Node) (y : List Nat) := Derives (Supply (fun _ => False) c y)

noncomputable section
open Classical
variable {B a d j k : Nat} {c : List Node} {y : List Nat}
  {P Q R : Node → Prop}

def countIn {α : Type} (xs : List α) (p : α → Prop) :=
  (xs.filter (fun v => decide (p v))).length

theorem count_pair {α : Type} (xs : List α) {p q r : α → Prop}
    (ok : ∀ v, p v → r v) (ok' : ∀ v, q v → r v)
    (dis : ∀ v, p v → q v → False) :
    countIn xs p + countIn xs q ≤ countIn xs r := by
  induction xs with
  | nil => simp [countIn]
  | cons a xs ih =>
    have hp := ok a
    have hq := ok' a
    have h := dis a
    unfold countIn at *
    simp only [List.filter_cons,decide_eq_true_eq]
    by_cases e : p a
    · simp only [ite_eq_left e,ite_eq_right (h e),ite_eq_left (hp e),List.length_cons]
      omega
    · by_cases f : q a
      · simp only [ite_eq_right e,ite_eq_left f,ite_eq_left (hq f),List.length_cons]
        omega
      · simp only [ite_eq_right e,ite_eq_right f]
        split <;> (try simp only [List.length_cons]) <;> omega

def credit (B : Nat) (c : List Node) (y : List Nat) (p : Node → Prop) :=
  B * countIn c p + countIn y (fun x => p ⟨x,0⟩)

theorem split_credit (ok : ∀ v, P v → R v) (ok' : ∀ v, Q v → R v)
    (dis : ∀ v, P v → Q v → False) :
    credit B c y P + credit B c y Q ≤ credit B c y R := by
  have h := Nat.mul_le_mul_left B (count_pair c ok ok' dis)
  have u := count_pair y (p:=fun x => P ⟨x,0⟩) (q:=fun x => Q ⟨x,0⟩)
    (r:=fun x => R ⟨x,0⟩) (fun _ => ok _) (fun _ => ok' _) (fun _ => dis _)
  rw [Nat.mul_add] at h
  unfold credit; omega

theorem all_credit (B : Nat) (c : List Node) (y : List Nat) :
    credit B c y (fun _ => True) = B*c.length+y.length := by
  simp [credit,countIn,List.filter_eq_self.mpr]

theorem cached_credit {v} (mem : v ∈ c) (pv : P v) :
    B ≤ credit B c y P := by
  have p : 0 < countIn c P := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨mem,decide_eq_true pv⟩)
  have h := Nat.mul_le_mul_left B (show 1 ≤ countIn c P from p)
  simp only [Nat.mul_one] at h
  unfold credit; omega

def Under (a j : Nat) (v : Node) := a ≤ v.lo ∧ v.stop ≤ a + 2^j

theorem fits {v} (e : Under a j v) :
    a ≤ v.lo ∧ v.lo < a+2^j := by
  have p := Nat.two_pow_pos v.ht
  unfold Under Node.stop at e
  omega

/-- Only the leaves of an interval need witnesses. Sources may be
ancestors, e.g. the central interval at the right-hand cut. -/
theorem interval_credit (B : Nat)
    (pays : ∀ x, a ≤ x → x < a+2^j →
      (∃ v ∈ c, P v) ∨ (x ∈ y ∧ P ⟨x,0⟩)) :
    min B (2^j) ≤ credit B c y P := by
  by_cases hit : ∃ v ∈ c, P v
  · obtain ⟨v,m,h⟩ := hit
    exact Nat.le_trans (Nat.min_le_left _ _) (cached_credit m h)
  · have h : 2^j ≤ countIn y (fun x => P ⟨x,0⟩) := by
      apply log_length (l:=a)
      intro x l u
      obtain ⟨mem,pr⟩ := (pays x l u).resolve_left hit
      exact List.mem_filter.mpr ⟨mem,decide_eq_true pr⟩
    unfold credit; omega

theorem witnesses {v : Node} (d : Made c y v) {x} (hx : Inside v x) :
    (∃ w ∈ c, Inside w x ∧ v.lo ≤ w.lo ∧ w.stop ≤ v.stop) ∨ x ∈ y := by
  obtain ⟨w,s,hw,l,u⟩ := trace_leaf d x hx
  rcases s with no|mem|⟨z,mem⟩
  · contradiction
  · exact .inl ⟨w,mem,hw,l,u⟩
  · simp only [Inside, Node.stop,z,Nat.pow_zero] at hw
    exact .inr (by rwa [show x = w.lo by omega])

theorem node_credit (B : Nat) (ok : Made c y ⟨a,j⟩) :
    min B (2^j) ≤ credit B c y (Under a j) := by
  apply interval_credit (a:=a) (j:=j)
  intro x l u
  rcases witnesses ok (x:=x) ⟨l,u⟩ with ⟨v,mem,_,b,e⟩|m
  · exact .inl ⟨_,mem,b,e⟩
  · exact .inr ⟨m,l,show x+2^0 ≤ a+2^j by simp only [Nat.pow_zero]; omega⟩

theorem absent_credit (b : Nat) (big : b+1 ≤ j) (ok : Made c y ⟨a,j⟩)
    (absent : (⟨a,j⟩ : Node) ∉ c) :
    2^b + 2^b ≤ credit (2^b) c y (Under a j) := by
  cases j with
  | zero => omega
  | succ j =>
    cases ok with
    | read s =>
      rcases s with no|m|⟨f,_⟩
      · contradiction
      · contradiction
      · simp at f
    | join l r =>
      have h : 2^b ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
      have hl := node_credit (2^b) l
      have hr := node_credit (2^b) r
      rw [Nat.min_eq_left h] at hl hr
      apply Nat.le_trans (Nat.add_le_add hl hr)
      apply split_credit
      · intro v hv
        simp only [Under,Nat.two_pow_succ] at hv ⊢
        exact ⟨hv.1,Nat.le_trans hv.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
      · intro v hv
        simp only [Under,Nat.two_pow_succ] at hv ⊢
        rw [←Nat.add_assoc]
        exact ⟨Nat.le_trans (Nat.le_add_right _ _) hv.1,hv.2⟩
      · intro v hv rv
        have p := Nat.two_pow_pos v.ht
        unfold Under Node.stop at hv rv
        omega

end
end Paths.Flow

/-! ## Slice -/

namespace Paths.Flow
noncomputable section

variable {a b d i j k x h m B : Nat} {c : List Node} {y : List Nat} {v : Node}

def region (x i : Nat) := Under (sib x i) i
def slice (x a d : Nat) (v : Node) :=
  ∃ i, a ≤ i ∧ i < a+d ∧ region x i v

theorem neighbour (p : region x i v) :
    v.lo / 2^i ≠ x / 2^i ∧ v.lo / 2^(i+1) = x / 2^(i+1) := by
  obtain ⟨l,u⟩ := fits p
  rw [Nat.pow_succ, ←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
  unfold sib at l u
  simp only at l u
  have pos := Nat.zero_le (x / 2^i / 2)
  split at l <;> rename_i e
  · rw [ite_eq_left e] at u
    have q := Nat.div_eq_of_lt_le l (by rwa [Nat.succ_mul])
    rw [q]; omega
  · rw [ite_eq_right e] at u
    have q := Nat.div_eq_of_lt_le l (by rwa [Nat.succ_mul])
    rw [q]; omega

theorem same_above (p : region x i v) (lt : i < j) :
    v.lo / 2^j = x / 2^j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lt
  rw [Nat.pow_add,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,(neighbour p).2]

theorem left_of (p : slice x a d v) (left : x < 2^(a+d)) : v.lo < 2^(a+d) := by
  obtain ⟨i,_,u,ok⟩ := p
  have h := same_above ok u
  rw [Nat.div_eq_of_lt left] at h
  exact (Nat.div_eq_zero_iff.mp h).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))

theorem east_of (p : slice (2^(a+d)) a d v) :
    2^(a+d) + 2^a ≤ v.lo := by
  obtain ⟨i,l,u,ok⟩ := p
  have m := (fits ok).1
  rw [sib_right (Nat.pow_dvd_pow _ u)] at m
  exact Nat.le_trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) l) _) m

def worth (B a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => worth B a n + min B (2^(a+n))

theorem worth_lo (h : k = b ∨ k = b+1) :
    worth (2^b) 0 k = 2^k-1 := by
  suffices ∀ i, i ≤ b+1 → worth (2^b) 0 i = 2^i-1 from this k (by omega)
  intro i hi
  induction i with
  | zero => simp [worth]
  | succ i ih =>
    have p := Nat.two_pow_pos i
    have le := Nat.pow_le_pow_right (n:=2) (by decide) (show i≤b by omega)
    rw [worth, Nat.zero_add, Nat.min_eq_right le, ih (by omega), Nat.two_pow_succ]; omega

theorem worth_hi (le : b ≤ k) (m : Nat) :
    worth (2^b) k m = (2^b)*m := by
  induction m with
  | zero => simp [worth]
  | succ m ih =>
    rw [worth, ih,Nat.min_eq_left (Nat.pow_le_pow_right (by decide) (by omega)),Nat.mul_succ]

theorem worth_all (h : k = b ∨ k = b+1) (m : Nat) :
    worth (2^b) 0 (k+m) = 2^k-1 + (2^b)*m := by
  induction m with
  | zero => simpa using worth_lo h
  | succ m ih =>
    rw [←Nat.add_assoc,worth, Nat.zero_add, ih, Nat.min_eq_left
      (Nat.pow_le_pow_right (by decide) (by omega)), Nat.mul_succ, Nat.add_assoc]

def Offers (c : List Node) (y : List Nat) (x a d : Nat) :=
  ∀ i, a ≤ i → i < a+d → Made c y ⟨sib x i,i⟩

theorem collect_credit (B moreCost : Nat)
    (make : ∀ i, a ≤ i → i < a+d → min B (2^i) ≤ credit B c y (region x i)) :
    worth B a d ≤ credit B c y (slice x a d) ∧
    ∀ i, a ≤ i → i < a+d → B+moreCost ≤ credit B c y (region x i) →
      worth B a d + moreCost ≤ credit B c y (slice x a d) := by
  induction d with
  | zero => exact ⟨Nat.zero_le _,by intro i _ _; omega⟩
  | succ d ih =>
    obtain ⟨lo,more⟩ := ih (fun i e u => make i e (by omega))
    have now := make (a+d) (by omega) (by omega)
    have pay : credit B c y (slice x a d) + credit B c y (region x (a+d)) ≤
        credit B c y (slice x a (d+1)) := by
      apply split_credit
      · rintro v ⟨i,l,u,p⟩
        exact ⟨i,l,by omega,p⟩
      · exact fun _ e => ⟨_,by omega,by omega,e⟩
      · rintro v ⟨i,l,u,p⟩ q
        exact (neighbour q).1 (same_above p u)
    rw [worth]
    refine ⟨Nat.le_trans (Nat.add_le_add lo now) pay,?_⟩
    intro i l u extra
    by_cases same : i=a+d
    · subst i; omega
    · have h := more i l (by omega) extra
      omega

theorem slice_credit (B : Nat) (make : Offers c y x a d) :
    worth B a d ≤ credit B c y (slice x a d) ∧
    ∀ i, a ≤ i → i < a+d → B+B ≤ credit B c y (region x i) →
      worth B a d + B ≤ credit B c y (slice x a d) :=
  collect_credit B B (fun i l u => node_credit B (make i l u))

end
end Paths.Flow

/-! ## Window -/

namespace Paths.Flow
noncomputable section

variable {a r b d i j k x m B : Nat} {c : List Node} {y : List Nat} {v : Node}

theorem right_when_clear (root : Made c y ⟨a,r⟩)
    (clear : ¬ ∃ w ∈ c, w.lo = a) (u : k < r) :
    Made c y ⟨a+2^k,k⟩ := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases root with
    | read s =>
      rcases s with h|e|⟨p,_⟩
      · contradiction
      · exact False.elim (clear ⟨_,e,rfl⟩)
      · simp at p
    | join l h =>
      by_cases same : k=r
      · subst k; exact h
      · exact ih l (by omega)

theorem right_offers (root : Made c y ⟨2^(k+m),k+m⟩)
    (clear : ¬ ∃ w ∈ c, w.lo = 2^(k+m)) :
    Offers c y (2^(k+m)) k m := by
  intro i _ u
  rw [sib_right (Nat.pow_dvd_pow _ u)]
  exact right_when_clear root clear u

def Middle (a k : Nat) (w : Node) := a ≤ w.lo ∧ w.lo < a + 2^k
def Pivot (a : Nat) (w : Node) := w.lo < a ∧ w.stop = a

theorem central (r : Nat) (h : B ≤ 2^k) (g : k ≤ r)
    (root : Made c y ⟨a,r⟩) : B ≤ credit B c y (Middle a k) := by
  have z := interval_credit (P:=Middle a k) (a:=a) (j:=k) (c:=c) (y:=y) B
  rw [Nat.min_eq_left h] at z
  apply z
  intro x l u
  have cap := Nat.pow_le_pow_right (n:=2) (by decide) g
  rcases witnesses root (x:=x) ⟨l, Nat.lt_of_lt_of_le u (Nat.add_le_add_left cap a)⟩ with
    ⟨w,mem,hw,b,_⟩|le
  · exact .inl ⟨_,mem,b,Nat.lt_of_le_of_lt hw.1 u⟩
  · exact .inr ⟨le,l,u⟩

theorem pivot_credit (bp : 0 < B) (p : Made c y ⟨0,r⟩) :
    1 ≤ credit B c y (Pivot (2^r)) := by
  have pos := Nat.two_pow_pos r
  have h := interval_credit (P:=Pivot (2^r)) (a:=2^r-1) (j:=0) (c:=c) (y:=y) B
  rw [Nat.pow_zero, Nat.min_eq_right bp] at h
  apply h
  intro x l u
  rcases witnesses p (x:=x) (by simp [Inside,Node.stop]; omega) with ⟨w,mem,hw,_,e⟩|le
  · change w.stop ≤ 0 + 2^r at e
    unfold Inside at hw
    exact .inl ⟨_,mem,by omega,by omega⟩
  · exact .inr ⟨le,by change x < 2^r; omega, by change x + 2^0 = 2^r; omega⟩

theorem west_of (p : slice x 0 r v) (h : x < 2^r) : v.lo < 2^r := by
  simpa using left_of p (by simpa using h)

theorem separated (h : slice (2^r-1) 0 r v) : v.stop < 2^r := by
  obtain ⟨i,_,u,_,e⟩ := h
  rw [Nat.zero_add] at u
  have pos := Nat.two_pow_pos r
  have w : 2^(i+1) ∣ 2^r-1+1 := by
    rw [Nat.sub_add_cancel pos]; exact Nat.pow_dvd_pow _ u
  have eq := sib_prev w
  rw [Nat.two_pow_succ] at eq
  have p := Nat.two_pow_pos i
  omega

theorem right_of (p : slice (2^r) 0 r v) : 2^r < v.lo := by
  obtain ⟨i,_,u,ok⟩ := p
  rw [Nat.zero_add] at u
  have m := (fits ok).1
  rw [sib_right (Nat.pow_dvd_pow _ u)] at m
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) m

theorem one_bound (h : B ≤ 2^k) (left : x < 2^(k+m))
    (root : Made c y ⟨2^(k+m),k+m⟩) :
    credit B c y (slice x 0 (k+m)) +
      credit B c y (slice (2^(k+m)) k m) + B ≤ B*c.length+y.length := by
  let a := 2^(k+m)
  have u : credit B c y (slice x 0 (k+m)) +
      credit B c y (slice a k m) ≤ credit B c y (fun v => v.lo < a ∨ a+2^k ≤ v.lo) := by
    apply split_credit
    · exact fun _ e => .inl (west_of e left)
    · exact fun _ e => .inr (east_of e)
    · intro v l r
      have le := west_of l left
      have ge := east_of r
      omega
  rw [←all_credit]
  apply Nat.le_trans (Nat.add_le_add u (central (k+m) h (by omega) root))
  apply split_credit (fun _ _ => trivial) (fun _ _ => trivial)
  intro v e p
  unfold Middle at p
  unfold a at e
  omega

theorem two_bound (bp : 0 < B) (root : Made c y ⟨0,r⟩)
    (hit : ∃ w ∈ c, w.lo = 2^r) :
    credit B c y (slice (2^r-1) 0 r) +
      credit B c y (slice (2^r) 0 r) + (B+1) ≤ B*c.length+y.length := by
  obtain ⟨w,mem,e⟩ := hit
  have first : credit B c y (slice (2^r-1) 0 r) + credit B c y (slice (2^r) 0 r) ≤
      credit B c y (fun v => v.stop < 2^r ∨ 2^r < v.lo) := by
    apply split_credit
    · exact fun _ p => .inl (separated p)
    · exact fun _ p => .inr (right_of p)
    · intro v l u
      have lt := separated l
      have gt := right_of u
      have pos := Nat.two_pow_pos v.ht
      unfold Node.stop at lt
      omega
  have second : B + 1 ≤ credit B c y (fun v => v.lo ≤ 2^r ∧ 2^r ≤ v.stop) := by
    apply Nat.le_trans (Nat.add_le_add
      (cached_credit (P:=fun v => v.lo = 2^r) (B:=B) (y:=y) mem e) (pivot_credit bp root))
    apply split_credit
    · intro v l
      exact ⟨Nat.le_of_eq l,by unfold Node.stop; rw [l]; exact Nat.le_add_right _ _⟩
    · exact fun v h => ⟨Nat.le_of_lt h.1,Nat.le_of_eq h.2.symm⟩
    · exact fun _ l u => Nat.ne_of_lt u.1 l
  rw [←all_credit]
  apply Nat.le_trans (Nat.add_le_add first second)
  apply split_credit (fun _ _ => trivial) (fun _ _ => trivial)
  intro v p q; omega

end
end Paths.Flow

/-! ## Flow -/

namespace Paths.Flow

/-- A relaxation of streaming. Each positive output is derivable from
that round's incoming cache and fresh leaf log. The outgoing cache is
derivable from the same sources. No workspace or output-order limit.
Preprocessing and output zero may choose any incoming cache for round 1. -/
structure Run (H S T : Nat) where
  cache : Nat → List Node
  log : Nat → List Nat
  size : ∀ x, 0 < x → x < 2^H → (cache x).length ≤ S
  cost : ∀ x, 0 < x → x < 2^H → (log x).length ≤ T
  out : ∀ x, 0 < x → x < 2^H → ∀ j < H, Made (cache x) (log x) ⟨sib x j,j⟩
  next : ∀ x, 0 < x → x+1 < 2^H → ∀ v ∈ cache (x+1), Made (cache x) (log x) v

variable {r k m b H S T x j : Nat} {c g : List Node} {y z : List Nat}

theorem push_left {v} (ok : Made c y v) : Made c (y++z) v := by
  apply Derives.mono _ ok
  intro w s
  rcases s with no|u|⟨a,t⟩
  · contradiction
  · exact .inr (.inl u)
  · exact .inr (.inr ⟨a,List.mem_append_left _ t⟩)

theorem push_right {v} (keep : ∀ u ∈ g, Made c y u) (ok : Made g z v) :
    Made c (y++z) v := by
  induction ok with
  | read h =>
    rcases h with no|u|⟨a,t⟩
    · contradiction
    · exact push_left (keep _ u)
    · exact .read (.inr (.inr ⟨a,List.mem_append_right _ t⟩))
  | join _ _ l r => exact .join l r

theorem at_left (p : Run (r+1) S T) (pos : 0 < x) (left : x < 2^r) :
    Offers (p.cache x) (p.log x) x 0 r ∧
      Made (p.cache x) (p.log x) ⟨2^r,r⟩ := by
  have out := p.out x pos (by rw [Nat.two_pow_succ]; omega)
  refine ⟨fun i _ hi => out i (by omega),?_⟩
  have e : sib x r = 2^r := by simp [sib,Nat.div_eq_of_lt left]
  rw [←e] -- affect only the node address
  exact out r (by omega)

structure Bill (r S T : Nat) (c : List Node) (y z : List Nat) : Prop where
  size : c.length ≤ S
  cost : y.length ≤ T
  next : z.length ≤ T
  left : Offers c y (2^r-1) 0 r
  right : Offers c (y++z) (2^r) 0 r
  west : Made c (y++z) ⟨0,r⟩
  east : Made c y ⟨2^r,r⟩

theorem at_cut (p : Run (r+1) S T) (rp : 0 < r) :
    Bill r S T (p.cache (2^r-1)) (p.log (2^r-1)) (p.log (2^r)) := by
  have pr : 1 < 2^r := Nat.one_lt_two_pow (by omega)
  have a : 2^r-1+1 = 2^r := by omega
  have top := Nat.two_pow_succ r
  have s := p.size (2^r-1) (by omega) (by omega)
  have u := p.cost (2^r-1) (by omega) (by omega)
  have w := p.cost (2^r) (by omega) (by omega)
  have o := p.out (2^r) (by omega) (by omega)
  have e := p.next (2^r-1) (by omega) (by omega)
  rw [a] at e
  obtain ⟨l,rt⟩ := at_left p (x:=2^r-1) (by omega) (by omega)
  refine ⟨s,u,w,l,fun i _ hi => push_right e (o i (by omega)),?_,rt⟩
  have f := o r (by omega)
  have eq : sib (2^r) r = 0 := by simp [sib,Nat.div_self (Nat.two_pow_pos r)]
  rw [eq] at f
  exact push_right e f

theorem bounds_one (h : k=b ∨ k=b+1) (lt : x < 2^(k+m))
    (root : Made c y ⟨2^(k+m),k+m⟩) (l : Offers c y x 0 (k+m))
    (rr : Offers c y (2^(k+m)) k m) :
    2^k-1 + 2^b*m ≤ credit (2^b) c y (slice x 0 (k+m)) ∧
    2^b*m ≤ credit (2^b) c y (slice (2^(k+m)) k m) ∧
    credit (2^b) c y (slice x 0 (k+m)) +
      credit (2^b) c y (slice (2^(k+m)) k m) + 2^b ≤ 2^b*c.length+y.length := by
  have u := (slice_credit (2^b) l).1
  have v := (slice_credit (2^b) rr).1
  rw [worth_all h] at u
  rw [worth_hi (by omega)] at v
  exact ⟨u,v,one_bound (Nat.pow_le_pow_right (by decide) (by omega)) lt root⟩

theorem bounds_two (h : k=b ∨ k=b+1) (p : Bill (k+m) S T c y z)
    (hit : ∃ w ∈ c, w.lo = 2^(k+m)) :
    2^k-1 + 2^b*m ≤ credit (2^b) c (y++z) (slice (2^(k+m)-1) 0 (k+m)) ∧
    2^k-1 + 2^b*m ≤ credit (2^b) c (y++z) (slice (2^(k+m)) 0 (k+m)) ∧
    credit (2^b) c (y++z) (slice (2^(k+m)-1) 0 (k+m)) +
      credit (2^b) c (y++z) (slice (2^(k+m)) 0 (k+m)) + (2^b+1)
      ≤ 2^b*c.length+(y.length+z.length) := by
  have e : Offers c (y++z) (2^(k+m)-1) 0 (k+m) :=
    fun i l u => push_left (p.left i l u)
  have u := (slice_credit (2^b) e).1
  have v := (slice_credit (2^b) p.right).1
  rw [worth_all h] at u v
  have a := two_bound (Nat.two_pow_pos b) p.west hit
  rw [List.length_append] at a
  exact ⟨u,v,a⟩

theorem basic_lower (p : Run (k+m+1) S (2^k)) (kp : 0 < k) : 2*m+1 ≤ S := by
  have a := at_cut p (by omega)
  suffices ∀ (c : List Node) (y z : List Nat), Bill (k+m) S (2^k) c y z → 2*m+1 ≤ S from
    this _ _ _ a
  intro c y z q
  by_cases small : S ≤ 2*m
  · have lim := Nat.mul_le_mul_left (2^k) (Nat.le_trans q.size small)
    rw [Nat.mul_comm 2 m, Nat.mul_two, Nat.mul_add] at lim
    have u := q.cost
    have w := q.next
    have big : 1 < 2^k := Nat.one_lt_two_pow (by omega)
    by_cases hit : ∃ v ∈ c, v.lo=2^(k+m)
    · obtain ⟨l,r,t⟩ := bounds_two (b:=k) (.inl rfl) q hit
      omega
    · have ap := Nat.two_pow_pos (k+m)
      obtain ⟨l,r,t⟩ := bounds_one (b:=k) (.inl rfl) (by omega) q.east q.left
        (right_offers q.east hit)
      omega
  · omega

end Paths.Flow

/-! ## Rigid -/

namespace Paths.Flow

variable {m b S x j : Nat} {c : List Node} {y z : List Nat}

def Stored (c : List Node) (x k m : Nat) :=
  ∀ i, k ≤ i → i < k+m → (⟨sib x i,i⟩ : Node) ∈ c

theorem one_rigid (bp : 0 < b) (sp : c.length ≤ 2*m+1) (cap : y.length ≤ 2^(b+1))
    (lt : x < 2^(b+1+m)) (root : Made c y ⟨2^(b+1+m),b+1+m⟩)
    (l : Offers c y x 0 (b+1+m)) (r : Offers c y (2^(b+1+m)) (b+1) m) :
    Stored c (2^(b+1+m)) (b+1) m ∧
    ∀ i, b+1 ≤ i → i < b+1+m → credit (2^b) c y (region x i) < 2^b+2^b := by
  have lim := Nat.mul_le_mul_left (2^b) sp
  rw [Nat.mul_comm 2 m, Nat.mul_two, Nat.mul_add,Nat.mul_one,Nat.mul_add] at lim
  have big : 1 < 2^b := Nat.one_lt_two_pow (by omega)
  obtain ⟨u,v,t⟩ := bounds_one (b:=b) (.inr rfl) lt root l r
  constructor
  · intro i a d
    by_cases mem : (⟨sib (2^(b+1+m)) i,i⟩ : Node) ∈ c
    · exact mem
    have h := (slice_credit (2^b) r).2 i a d (absent_credit b a (r i a d) mem)
    rw [worth_hi (by omega)] at h
    omega
  · intro i a d
    by_cases ge : 2^b+2^b ≤ credit (2^b) c y (region x i)
    · have h := (slice_credit (2^b) l).2 i (Nat.zero_le _) (by omega) ge
      rw [worth_all (b:=b) (.inr rfl)] at h
      omega
    · omega

theorem cut_rigid (bp : 0 < b) (small : S ≤ 2*m+1)
    (p : Bill (b+1+m) S (2^(b+1)) c y z) : Stored c (2^(b+1+m)) (b+1) m := by
  have sp := Nat.le_trans p.size small
  by_cases hit : ∃ v ∈ c, v.lo=2^(b+1+m)
  · have lim := Nat.mul_le_mul_left (2^b) sp
    rw [Nat.mul_comm 2 m, Nat.mul_two, Nat.mul_add,Nat.mul_one,Nat.mul_add] at lim
    have big : 1 < 2^b := Nat.one_lt_two_pow (by omega)
    have yb := p.cost
    have zb := p.next
    obtain ⟨u,v,t⟩ := bounds_two (b:=b) (.inr rfl) p hit
    intro i a d
    by_cases mem : (⟨sib (2^(b+1+m)) i,i⟩ : Node) ∈ c
    · exact mem
    have h := (slice_credit (2^b) p.right).2 i (Nat.zero_le _) (by omega)
      (absent_credit b a (p.right i (by omega) (by omega)) mem)
    rw [worth_all (b:=b) (.inr rfl)] at h
    omega
  · have pos := Nat.two_pow_pos (b+1+m)
    exact (one_rigid bp sp p.cost (by omega) p.east p.left (right_offers p.east hit)).1

theorem rigid_step (p : Run (b+1+m+1) S (2^(b+1))) (bp : 0 < b) (small : S ≤ 2*m+1)
    (pos : 0 < x) (below : x+1 < 2^(b+1+m))
    (after : Stored (p.cache (x+1)) (2^(b+1+m)) (b+1) m) :
    Stored (p.cache x) (2^(b+1+m)) (b+1) m ∧
    ∀ i, b+1 ≤ i → i < b+1+m →
      credit (2^b) (p.cache x) (p.log x) (region x i) < 2^b+2^b := by
  have top := Nat.two_pow_succ (b+1+m)
  obtain ⟨l,root⟩ := at_left p pos (by omega)
  exact one_rigid bp (Nat.le_trans (p.size x pos (by omega)) small)
    (p.cost x pos (by omega)) (by omega) root l
    (fun j a u => p.next x pos (by omega) _ (after j a u))

/-- Tight space at the midpoint forces the same future high right
roots to have been present at the beginning of every prior round. -/
theorem backwards (p : Run (b+1+m+1) S (2^(b+1))) (bp : 0 < b) (small : S ≤ 2*m+1)
    (pos : 0 < x) (below : x < 2^(b+1+m)) :
    Stored (p.cache x) (2^(b+1+m)) (b+1) m := by
  generalize gap : 2^(b+1+m) - (x+1) = d
  induction d generalizing x with
  | zero =>
    rw [show x = 2^(b+1+m)-1 by omega]
    exact cut_rigid bp small (at_cut p (by omega))
  | succ d ih =>
    exact (rigid_step p bp small pos (by omega) (ih (x:=x+1) (by omega) (by omega) (by omega))).1

theorem must_keep {a i : Nat} (ge : b+1 ≤ i) (make : Made c y ⟨a,i⟩)
    (low : credit (2^b) c y (Under a i) < 2^b+2^b) :
    (⟨a,i⟩ : Node) ∈ c := by
  by_cases mem : (⟨a,i⟩ : Node) ∈ c
  · exact mem
  · exact False.elim (Nat.not_le_of_gt low (absent_credit b ge make mem))

theorem nested_cost {a k : Nat} (mem : (⟨a,k+1⟩ : Node) ∈ c)
    (ok : Made c y ⟨a+2^k,k⟩) (le : b ≤ k) :
    2^b+2^b ≤ credit (2^b) c y (Under a (k+1)) := by
  have f := node_credit (2^b) ok
  rw [Nat.min_eq_left (Nat.pow_le_pow_right (by decide) le)] at f
  apply Nat.le_trans (Nat.add_le_add
    (cached_credit (P:=fun v => v=⟨a,k+1⟩) (B:=2^b) (y:=y) mem rfl) f)
  apply split_credit
  · rintro _ rfl
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro v h
    simp only [Under,Nat.two_pow_succ] at h ⊢
    rw [←Nat.add_assoc]
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) h.1,h.2⟩
  · rintro _ rfl h
    have h' : a+2^k ≤ a := h.1
    exact Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.two_pow_pos k)) h'

/-- Two consecutive rounds around 2W require a high sibling and its
right child. Both cannot be paid for with the single spare credit. -/
theorem sharp_lower (p : Run (b+1+m+1) S (2^(b+1))) (bp : 0 < b) (mp : 2 ≤ m) :
    2*m+2 ≤ S := by
  by_cases small : S ≤ 2*m+1
  · let k := b+1
    let n := 2^(k+1)
    have hn : 1 < n := Nat.one_lt_two_pow (by omega)
    have gap : n+1 < 2^(b+1+m) := by
      have ge := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1+1 ≤ b+1+m by omega)
      rw [Nat.two_pow_succ (k+1)] at ge
      change n+n ≤ _ at ge
      omega
    have e : n-1+1 = n := by omega
    have c₁ := backwards p bp small (x:=n) (by omega) (by omega)
    have c₂ := backwards p bp small (x:=n+1) (by omega) gap
    have t₁ := (rigid_step p bp small (x:=n-1) (by omega) (by omega) (by rwa [e])).2
      (k+1) (by omega) (by omega)
    have t₂ := (rigid_step p bp small (x:=n) (by omega) gap c₂).2 k (by omega) (by omega)
    have top := Nat.two_pow_succ (b+1+m)
    have m₁ := must_keep (b:=b) (i:=k+1) (by omega)
      (p.out (n-1) (by omega) (by omega) (k+1) (by omega)) t₁
    have m₂ := must_keep (b:=b) (i:=k) (by omega)
      (p.out n (by omega) (by omega) k (by omega)) t₂
    have prev : sib (n-1) (k+1) = n := by
      have div : (n-1) / 2^(k+1) = 0 := Nat.div_eq_of_lt (show n-1 < n by omega)
      simp [sib,div,n]
    have nxt := sib_right (x:=n) (j:=k) (Nat.dvd_refl _)
    rw [prev] at m₁
    rw [nxt] at m₂
    have get := p.next (n-1) (by omega) (by omega) ⟨n+2^k,k⟩ (by rwa [e])
    unfold region at t₁
    rw [prev] at t₁
    exact False.elim (Nat.not_le_of_gt t₁ (nested_cost m₁ get (by omega)))
  · omega

end Paths.Flow

/-! ## Output -/

/-! Streaming upper bounds use the very same bounded machine.
After emitting the path, postprocessing may overwrite old output slots.
The prefix of length d is discarded together with the accumulator. -/
namespace Paths.Machine

def reset (d : Nat) (s : State) : State :=
  ⟨fun i => if i < d then s.mem d else s.mem i, s.mem d⟩

theorem retained {d i : Nat} (s : State) (le : d ≤ i) :
    (reset d s).mem i = s.mem i := by simp [reset,Nat.not_lt_of_le le]

def keep (d S : Nat) (s : State) : List Node :=
  List.ofFn (fun i : Fin (S-d) => s.mem (d+i))

def Emits (H S d T U n : Nat) (s z : State) : Prop :=
  ∃ u l f l' f', Exec S (2^H) (reset d s) u l f ∧ View u H n ∧
    Exec S (2^H) u z l' f' ∧ l+l' ≤ T ∧ f+f' ≤ U

structure Streamer (H S d T U : Nat) where
  room : d < S
  good : Nat → State → Prop
  start : ∀ s, ∃ u z l f l' f', Exec S (2^H) s u l f ∧ View u H 0 ∧
    Exec S (2^H) u z l' f' ∧ good 0 z
  step : ∀ x s, x+1 < 2^H → good x s → ∃ z, Emits H S d T U (x+1) s z ∧ good (x+1) z

variable {H S d T U n : Nat} {s z : State}

theorem mem_keep (s : State) {i d S : Nat} (a : d ≤ i) (b : i < S) :
    s.mem i ∈ keep d S s := by
  apply List.mem_ofFn.mpr
  exact ⟨⟨i-d,by omega⟩, congrArg s.mem (Nat.add_sub_of_le a)⟩

theorem keep_mem {v} (h : v ∈ keep d S s) : ∃ i < S, v = s.mem i := by
  obtain ⟨i,e⟩ := List.mem_ofFn.mp h
  exact ⟨d+i,by omega,e.symm⟩

theorem stream_log (hd : d < S) (sp : H ≤ S) (e : Emits H S d T U n s z) :
    ∃ y : List Nat, y.length ≤ T ∧
      (∀ j < H, Flow.Made (keep d S s) y ⟨sib n j,j⟩) ∧
      ∀ v ∈ keep d S z, Flow.Made (keep d S s) y v := by
  obtain ⟨u,l,f,l',f',a,b,w,le,_⟩ := e
  obtain ⟨y,len,_,step₁⟩ := extraction a
  obtain ⟨q,lim,_,step₂⟩ := extraction w
  let P := Supply (fun _ => False) (keep d S s) (y++q)
  have self : ∀ i, d ≤ i → i < S → Derives P (s.mem i) :=
    fun _ x t => .read (.inr (.inl (mem_keep s x t)))
  have cold : Knows P S (reset d s) := by
    refine ⟨?_,self d (Nat.le_refl _) hd⟩
    intro j h
    by_cases low : j < d
    · simp only [reset,ite_eq_left low]; exact self d (Nat.le_refl _) hd
    · rw [retained s (by omega : d ≤ j)]
      exact self j (by omega) h
  have atOut := step₁ P cold (fun _ h => .inr (.inr ⟨rfl,List.mem_append_left _ h⟩))
  have atEnd := step₂ P atOut (fun _ h => .inr (.inr ⟨rfl,List.mem_append_right _ h⟩))
  refine ⟨y++q, by rw [List.length_append,len,lim]; exact le,?_,?_⟩
  · intro j hj
    rw [←b j hj]
    exact atOut.1 j (by omega)
  · intro v h
    obtain ⟨i,hi,rfl⟩ := keep_mem h
    exact atEnd.1 i hi

theorem of_streamer (p : Streamer H S d T U) (sp : H ≤ S) :
    Nonempty (Flow.Run H (S-d) T) := by
  let zero : State := ⟨fun _ => ⟨0,0⟩,⟨0,0⟩⟩
  obtain ⟨_,s,_,_,_,_,_,_,_,ok₀⟩ := p.start zero
  have advance : ∀ (x : Nat) (t : State), ∃ (v : State) (y : List Nat),
      x+1 < 2^H → p.good x t →
      p.good (x+1) v ∧ y.length ≤ T ∧
      (∀ j < H, Flow.Made (keep d S t) y ⟨sib (x+1) j,j⟩) ∧
      ∀ w ∈ keep d S v, Flow.Made (keep d S t) y w := by
    intro x t
    by_cases a : x+1 < 2^H ∧ p.good x t
    · obtain ⟨v,e,ok⟩ := p.step x t a.1 a.2
      obtain ⟨y,h,g,q⟩ := stream_log p.room sp e
      exact ⟨v,y,fun _ _ => ⟨ok,h,g,q⟩⟩
    · exact ⟨zero,[],fun u r => False.elim (a ⟨u,r⟩)⟩
  let pick (x : Nat) (t : State) := Classical.choose (advance x t)
  let logs (x : Nat) (t : State) := Classical.choose (Classical.choose_spec (advance x t))
  let run := Nat.rec (motive:=fun _ => State) s pick
  have good : ∀ x, x < 2^H → p.good x (run x) := by
    intro x lt
    induction x with
    | zero => exact ok₀
    | succ x ih =>
      exact (Classical.choose_spec (Classical.choose_spec (advance x (run x))) lt (ih (by omega))).1
  refine ⟨⟨fun x => keep d S (run (x-1)),fun x => logs (x-1) (run (x-1)),?_,?_,?_,?_⟩⟩
  · intro x _ _; simp [keep]
  · rintro (_|x) pos lt
    · omega
    exact (Classical.choose_spec (Classical.choose_spec (advance x (run x))) lt
      (good x (by omega))).2.1
  · rintro (_|x) pos lt
    · omega
    exact (Classical.choose_spec (Classical.choose_spec (advance x (run x))) lt
      (good x (by omega))).2.2.1
  · rintro (_|x) pos lt
    · omega
    exact (Classical.choose_spec (Classical.choose_spec (advance x (run x))) (by omega)
      (good x (by omega))).2.2.2

end Paths.Machine

/-! ## CarryOut -/

namespace Paths.Machine
open RealTime

variable {b m x k t H S : Nat} {s : State}

def Prepared (b m x : Nat) (s : State) :=
  Matches s (height b m) m (bank b m x) ∧
  ((2^(b+1) ∣ x+1 ∧ High s (b+1) (height b m) x ∧
    s.mem b = ⟨x+1-2^(b+1),b+1⟩) ∨
   (¬2^(b+1) ∣ x+1 ∧ High s b (height b m) (x+1)))

theorem prepared_reset (p : Prepared b m x s) : Prepared b m x (reset b s) := by
  have h : b < height b m := by unfold height; omega
  refine ⟨fun i u => (retained _ (by omega : b ≤ height b m+i)).trans (p.1 i u),?_⟩
  rcases p.2 with ⟨w,l,e⟩|⟨no,l⟩
  · exact .inl ⟨w,fun j a d => (retained _ (by omega : b ≤ j)).trans (l j a d),
      (retained _ (Nat.le_refl _)).trans e⟩
  · exact .inr ⟨no,fun j a d => (retained _ a).trans (l j a d)⟩

-- Charge the first k merges of a long fold to the preceding output.
-- A short fold ends at level b. Smaller changes require no summary.
theorem prepare (hx : x < 2^(height b m)) (ok : Invariant b m x s) :
    ∃ z l f, Exec (height b m+m) (2^(height b m)) s z l f ∧
      l ≤ 1 ∧ f ≤ b+1 ∧ Prepared b m x z := by
  let H := height b m
  have bound : b+1 < height b m := by unfold height; omega
  have write : ∀ d, d ≤ b+1 → 2^d ∣ x+1 →
      ∃ z, Exec (H+m) (2^H) s z 1 d ∧ Matches z H m (bank b m x) ∧
        High z (b+1) H x ∧ z.mem b = ⟨x+1-2^d,d⟩ := by
    intro d lim w
    let v : State := ⟨s.mem,⟨x+1-2^d,d⟩⟩
    have e : Exec (H+m) (2^H) s v 1 d :=
      fold_exec hx (by omega) ok.1 (by omega) w
    have st : Exec (H+m) (2^H) v (save v b) 0 0 := .store _ (by unfold H; omega)
    refine ⟨_,e.seq st,?_,?_,saved _ _⟩
    · intro i hi
      rw [other _ (by unfold H; omega)]
      exact ok.2 i hi
    · intro i li ui
      rw [other _ (by omega)]
      exact ok.1 i ui
  by_cases big : 2^(b+1) ∣ x+1
  · obtain ⟨z,e,r,h,y⟩ := write (b+1) (by omega) big
    exact ⟨z,_,_,e,Nat.le_refl _,Nat.le_refl _,r,.inl ⟨big,h,y⟩⟩
  by_cases mid : 2^b ∣ x+1
  · obtain ⟨z,e,r,h,y⟩ := write b (by omega) mid
    refine ⟨z,_,_,e,Nat.le_refl _,by omega,r,.inr ⟨big,?_⟩⟩
    intro i lo hi
    by_cases same : i=b
    · subst i
      have eq := sib_left mid big
      rw [y]; congr 1; omega
    · rw [regular big (by omega : b < i)]
      exact h i (by omega) hi
  · refine ⟨s,0,0,.idle _,by omega,by omega,ok.2,.inr ⟨big,?_⟩⟩
    intro i lo hi
    have p : ¬ 2^i ∣ x+1 := fun w => mid (Nat.dvd_trans (Nat.pow_dvd_pow 2 lo) w)
    rw [stable p]
    exact ok.1 i hi

theorem finish_fold (sp : H ≤ S) (old : High s k H x)
    (ht : t ≤ H) (kt : k ≤ t) (w : 2^t ∣ x+1)
    (start : s.acc = ⟨x+1-2^k,k⟩) :
    Exec S (2^H) s ⟨s.mem,⟨x+1-2^t,t⟩⟩ 0 (t-k) := by
  induction t with
  | zero =>
    have e : k=0 := by omega
    subst k
    rw [←start]
    exact .idle _
  | succ t ih =>
    by_cases done : k=t+1
    · subst k; rw [←start,Nat.sub_self]; exact .idle _
    have e := ih (by omega) (by omega) (twodiv w).1
    have lp := sib_prev w
    have left := old t (by omega) (by omega)
    rw [show sib x t = x+1-2^(t+1) by omega] at left
    let u : State := ⟨s.mem,⟨x+1-2^t,t⟩⟩
    have right : u.acc = ⟨x+1-2^(t+1) + 2^t,t⟩ := by
      rw [Nat.two_pow_succ] at lp ⊢
      change Node.mk (x+1-2^t) t = _
      congr 1; omega
    have op : Exec S (2^H) u ⟨s.mem,⟨x+1-2^(t+1),t+1⟩⟩ 0 1 :=
      .merge (by omega : t < S) left right
    exact (e.seq op).count rfl (by omega)

theorem resume (inside : x+1 < 2^(height b m)) (small : m < 2^(b+1))
    (ok : Prepared b m x s) (big : 2^(b+1) ∣ x+1) :
    ∃ z f, Exec (height b m+m) (2^(height b m)) s z 0 f ∧ f ≤ m ∧
      High z (b+1) (height b m) (x+1) ∧ Matches z (height b m) m (bank b m (x+1)) := by
  obtain ⟨_,prior,cell⟩ := ok.2.resolve_right (fun e => e.1 big)
  obtain ⟨t,ht,w,no⟩ := last_change (by omega) inside
  have le : b+1 ≤ t := by
    by_cases a : t+1 ≤ b+1
    · exact False.elim (no (Nat.dvd_trans (Nat.pow_dvd_pow _ a) big))
    · omega
  let H := height b m
  let u : State := ⟨s.mem,s.mem b⟩
  let v : State := ⟨s.mem,⟨x+1-2^t,t⟩⟩
  have load : Exec (H+m) (2^H) s u 0 0 := .load _ (by unfold H; omega : b < H+m)
  have fold : Exec (H+m) (2^H) u v 0 (t-(b+1)) :=
    finish_fold (s:=u) (Nat.le_add_right _ m) prior (by omega) le w cell
  have st : Exec (H+m) (2^H) v (save v t) 0 0 := .store _ (by unfold H; omega)
  have eq : bank b m x = bank b m (x+1) := by
    rcases elapsed_step small x with e|⟨_,ne,_⟩
    · unfold bank; rw [e]
    · contradiction
  have supply : ∀ j, b+1 ≤ j → j < t →
      ∃ i < m, (save v t).mem (H+i) = ⟨sib (x+1) j,j⟩ := by
    intro j lo jt
    have div := Nat.dvd_trans (Nat.pow_dvd_pow 2 jt) w
    obtain ⟨i,im,r⟩ := ready_right inside (by omega) lo div
    rw [←eq] at r
    refine ⟨i,im,?_⟩
    rw [other _ (by unfold H; omega),sib_right div]
    exact (ok.1 i im).trans r
  obtain ⟨z,op,rights,fr⟩ := scatter (save v t) t (by unfold H; omega) supply
  refine ⟨z,_,((load.seq fold).seq st).seq op,by unfold height at ht; omega,?_,?_⟩
  · intro j dj jh
    rcases Nat.lt_trichotomy j t with l|e|g
    · exact rights _ dj l
    · subst j
      rw [fr _ (by omega),saved]
      have hv := sib_left w no
      change Node.mk (x+1-2^t) t = _
      congr 1; omega
    · rw [fr _ (by omega),other _ (by omega),regular no g]
      exact prior _ dj jh
  · intro j hj
    rw [fr _ (by omega),other _ (by omega),←eq]
    exact ok.1 j hj

end Paths.Machine

/-! ## Live -/

namespace Paths.Machine
open RealTime

/-- An update through the instant of emission. The postprocessing
reserve is one leaf and k merges. -/
theorem before_emit {b m x : Nat} {s : State} (small : m < 2^(b+1))
    (inside : x+1 < 2^(height b m)) (ok : Prepared b m x s) :
    ∃ u l f, Exec (height b m+m) (2^(height b m)) s u l f ∧
      l+1 ≤ 2^(b+1) ∧ f+(b+1) ≤ 2^(b+1)-1+m ∧ Invariant b m (x+1) u := by
  have lim : b+1 < height b m := by unfold height; omega
  by_cases big : 2^(b+1) ∣ x+1
  · obtain ⟨v,f,e,cap,h,a⟩ := resume inside small ok big
    obtain ⟨z,run,inv⟩ := finish inside (by omega) h a
    have gap := pow_gap (b+1)
    exact ⟨z,_,_,e.seq run,by omega,by omega,inv⟩
  · have hi := (ok.2.resolve_left (fun h => big h.1)).2
    have power := Nat.two_pow_succ b
    have gap := pow_gap b
    rcases elapsed_step small x with same|⟨hm,_,adv⟩
    · have eq : bank b m (x+1) = bank b m x := by unfold bank; rw [same]
      have aux := ok.1
      rw [←eq] at aux
      obtain ⟨z,run,inv⟩ := finish inside (by omega) hi aux
      exact ⟨z,_,_,run,by omega,by omega,inv⟩
    · obtain ⟨v,g,op,cg,bank',stable'⟩ := tick_exec hm adv ok.1
      have newHigh : High v b (height b m) (x+1) :=
        fun j l r => (stable' j l r).trans (hi j l r)
      obtain ⟨z,run,inv⟩ := finish inside (by omega) newHigh bank'
      exact ⟨z,_,_,op.seq run,by omega,by omega,inv⟩

def flow_device (b m : Nat) (small : m < 2^(b+1)) :
    Streamer (height b m) (height b m+m) b (2^(b+1)) (2^(b+1)-1+m) where
  room := by unfold height; omega
  good := Prepared b m
  start s := by
    obtain ⟨u,e,i⟩ := setup b m s
    obtain ⟨z,_,_,f,_,_,a⟩ := prepare (Nat.two_pow_pos _) i
    exact ⟨u,z,_,_,_,_,e,i.1,f,a⟩
  step x s inside ok := by
    obtain ⟨u,_,_,e,cl,cf,i⟩ := before_emit small inside (prepared_reset ok)
    obtain ⟨z,_,_,f,ll,ff,a⟩ := prepare inside i
    exact ⟨z,⟨u,_,_,_,_,e,i.1,f,by omega,by omega⟩,a⟩

theorem flow_upper {b m : Nat} (small : m < 2^(b+1)) :
    Nonempty (Flow.Run (b+1+m+1) (2*m+2) (2^(b+1))) := by
  have r := of_streamer (flow_device b m small) (Nat.le_add_right _ _)
  unfold height at r
  rwa [show b+1+m+1+m-b = 2*m+2 by omega] at r

end Paths.Machine

/-! ## Tiny -/

namespace Paths.Machine

variable {k m x : Nat} {s : State}

-- For m=1 there is only one high right subtree to precompute.
def Fixed (k m : Nat) (s : State) :=
  m = 1 → s.mem (k+m+1) = ⟨2^(k+1)+2^k,k⟩

def Short (k m x : Nat) (s : State) :=
  Fixed k m s ∧ (x+1 < 2^(k+m+1) → High s k (k+m+1) (x+1))

theorem one_future {j : Nat} (sm : m ≤ 1) (inside : x+1 < 2^(k+m+1))
    (lo : k ≤ j) (div : 2^(j+1) ∣ x+1) :
    m=1 ∧ j=k ∧ x+1=2^(k+1) := by
  have a := Nat.le_of_dvd (by omega : 0 < x+1) div
  have small : j+1 < k+m+1 := by
    by_cases ge : k+m+1 ≤ j+1
    · have q := Nat.pow_le_pow_right (n:=2) (by decide) ge; omega
    · omega
  have eq : j=k := by omega
  subst j
  have em : m=1 := by omega
  subst m
  rw [Nat.two_pow_succ (k+1)] at inside
  have dz := Nat.dvd_sub div (Nat.dvd_refl (2^(k+1)))
  have e : x+1 = 2^(k+1) := by
    by_cases h : 2^(k+1) < x+1
    · have t := Nat.le_of_dvd (by omega : 0 < x+1-2^(k+1)) dz
      omega
    · omega
  exact ⟨rfl,rfl,e⟩

theorem fixed_setup (k m : Nat) (s : State) :
    ∃ u l f, Exec (k+m+1+m) (2^(k+m+1)) s u l f ∧ View u (k+m+1) 0 ∧ Fixed k m u := by
  let H := k+m+1
  have init : ∃ v l f, Exec (H+m) (2^H) s v l f ∧ Fixed k m v := by
    by_cases one : m=1
    · have lim : 2^(k+1)+2^k+2^k ≤ 2^H := by
        unfold H; rw [one, Nat.add_assoc,←Nat.two_pow_succ,←Nat.two_pow_succ]
        exact Nat.le_refl _
      obtain ⟨v,e,r,_⟩ := root s (by unfold H; omega : k ≤ H+m) lim
      have st : Exec (H+m) (2^H) v (save v H) 0 0 := .store _ (by omega)
      exact ⟨_,_,_,e.seq st,fun _ => (saved _ H).trans r⟩
    · exact ⟨s,_,_,.idle _,fun e => False.elim (one e)⟩
  obtain ⟨v,_,_,e,ok⟩ := init
  obtain ⟨u,f,view,fr⟩ := rebuild v (Nat.two_pow_pos H) (Nat.le_refl H) (Nat.le_add_right H m)
  exact ⟨u,_,_,e.seq f,view,fun em => (fr _ (Nat.le_refl H)).trans (ok em)⟩

theorem fixed_prepare (sm : m ≤ 1) (view : View s (k+m+1) x) (aux : Fixed k m s) :
    ∃ z l f, Exec (k+m+1+m) (2^(k+m+1)) s z l f ∧ l ≤ 1 ∧ f ≤ k+m ∧ Short k m x z := by
  let H := k+m+1
  by_cases inside : x+1 < 2^(k+m+1)
  · obtain ⟨t,ht,w,no⟩ := last_change (by omega) inside
    by_cases kt : k ≤ t
    · let v : State := ⟨s.mem,⟨x+1-2^t,t⟩⟩
      have e : Exec (H+m) (2^H) s v 1 t :=
        fold_exec (H:=H) (by unfold H; omega) (by unfold H; omega) view (by unfold H; omega) w
      have st : Exec (H+m) (2^H) v (save v t) 0 0 := .store _ (by unfold H; omega)
      have supply : ∀ j, k ≤ j → j < t →
          ∃ i < m, (save v t).mem (H+i) = ⟨sib (x+1) j,j⟩ := by
        intro j lo jt
        have div := Nat.dvd_trans (Nat.pow_dvd_pow 2 jt) w
        obtain ⟨em,ej,ex⟩ := one_future sm inside lo div
        refine ⟨0,by omega,?_⟩
        rw [other _ (by unfold H; omega),sib_right div,ej,ex]
        exact aux em
      obtain ⟨z,op,rights,fr⟩ := scatter (save v t) t (by unfold H; omega) supply
      refine ⟨z,_,_,(e.seq st).seq op,by omega,by omega,?_,?_⟩
      · intro em
        rw [fr _ (by omega),other _ (by omega)]
        exact aux em
      · intro _ j dj jh
        rcases Nat.lt_trichotomy j t with l|eq|g
        · exact rights _ dj l
        · subst j
          rw [fr _ (by omega),saved]
          have hv := sib_left w no
          change Node.mk (x+1-2^t) t = _
          congr 1; omega
        · rw [fr _ (by omega),other _ (by omega),regular no g]
          exact view _ jh
    · refine ⟨s,_,_,.idle _,by omega,by omega,aux,?_⟩
      intro _ j dj jh
      rw [regular no (by omega : t < j)]
      exact view _ jh
  · exact ⟨s,_,_,.idle _,by omega,by omega,aux,fun e => False.elim (inside e)⟩

def small_device (k m : Nat) (sm : m ≤ 1) :
    Streamer (k+m+1) (k+m+1+m) k (2^k) (2^k-1+m) where
  room := by omega
  good := Short k m
  start s := by
    obtain ⟨u,_,_,e,v,a⟩ := fixed_setup k m s
    obtain ⟨z,_,_,f,_,_,p⟩ := fixed_prepare sm v a
    exact ⟨u,z,_,_,_,_,e,v,f,p⟩
  step x s inside ok := by
    obtain ⟨u,e,low,fr⟩ := rebuild (reset k s) inside (by omega : k ≤ k+m+1) (Nat.le_add_right _ m)
    have view : View u (k+m+1) (x+1) := by
      intro j hj
      by_cases l : j<k
      · exact low j l
      · rw [fr _ (by omega),retained s (by omega : k ≤ j)]
        exact ok.2 inside j (by omega) hj
    have aux : Fixed k m u := by
      intro em
      rw [fr _ (by omega),retained s (by omega : k ≤ k+m+1)]
      exact ok.1 em
    obtain ⟨z,_,_,f,ll,ff,a⟩ := fixed_prepare sm view aux
    have gap := pow_gap k
    exact ⟨z,⟨u,_,_,_,_,e,view,f,by omega,by omega⟩,a⟩

end Paths.Machine

namespace Paths.Flow

def minimum (m : Nat) := if m ≤ 1 then 2*m+1 else 2*m+2

def enlarge {H t u T} (le : t ≤ u) (p : Run H t T) : Run H u T :=
  ⟨p.cache,p.log,fun i a b => Nat.le_trans (p.size i a b) le,p.cost,p.out,p.next⟩

/-- Exact minimum *retained* storage even with unlimited workspace and
arbitrary streaming of each path. Every upper bound is realized by
the bounded peak machine with the same two operation caps. -/
theorem exact_streaming {k m : Nat} (kp : 0 < k) (small : m < 2^k) (S : Nat) :
    Nonempty (Run (k+m+1) S (2^k)) ↔ minimum m ≤ S := by
  unfold minimum
  by_cases sm : m ≤ 1
  · rw [ite_eq_left sm]
    constructor
    · rintro ⟨p⟩; exact basic_lower p kp
    · intro le
      obtain ⟨p⟩ := Machine.of_streamer (Machine.small_device k m sm) (Nat.le_add_right _ _)
      exact ⟨enlarge (by omega) p⟩
  · rw [ite_eq_right sm]
    cases k with
    | zero => omega
    | succ b =>
      have bp : 0 < b := by
        by_cases e : b=0
        · subst b; simp at small; omega
        · omega
      constructor
      · rintro ⟨p⟩; exact sharp_lower p bp (by omega)
      · intro le
        obtain ⟨p⟩ := Machine.flow_upper small
        exact ⟨enlarge le p⟩

theorem stream20 (S : Nat) : Nonempty (Run 20 S 16) ↔ 32 ≤ S :=
  exact_streaming (k:=4) (m:=15) (by decide) (by decide) S

end Paths.Flow

/-! ## Occupation -/

/-! Simultaneous storage lower bound. A transition is relaxed to
arbitrary closure under merges between individual leaf events.
Immediately after each leaf event the capacity is enforced and only
the new leaf and surviving old labels can be present. -/
namespace Paths.Space
open Flow

variable {p a j h : Nat} {c g q : List Node} {y z : List Nat} {v : Node}

inductive Walk (p : Nat) : List Node → List Node → List Nat → Prop
  | free {c q : List Node} : q.length ≤ p → (∀ w ∈ q, Made c [] w) → Walk p c q []
  | fresh {c q : List Node} (x : Nat) : q.length ≤ p → (∀ w ∈ q, w ∈ c ∨ w=⟨x,0⟩) →
      Walk p c q [x]
  | seq {c g q : List Node} {y z : List Nat} : Walk p c g y → Walk p g q z → Walk p c q (y++z)

theorem from_cache (y : List Nat) (mem : v ∈ c) : Made c y v := .read (.inr (.inl mem))

theorem include_log (z : List Nat) (old : Made c y v) : Made c (z++y) v := by
  apply Derives.mono _ old
  intro w s
  rcases s with no|u|⟨a,t⟩
  · contradiction
  · exact .inr (.inl u)
  · exact .inr (.inr ⟨a,List.mem_append_right _ t⟩)

theorem Walk.sound (op : Walk p c q y) : ∀ w ∈ q, Made c y w := by
  induction op with
  | free _ ok => exact ok
  | fresh x _ e =>
    intro v mem
    rcases e _ mem with prev | same
    · exact from_cache _ prev
    · subst v; exact .read (.inr (.inr ⟨rfl,by simp⟩))
  | seq _ _ ih₁ ih₂ => exact fun _ h => push_right ih₁ (ih₂ _ h)

theorem one_unit (ok : Made c [] ⟨a,j⟩) : 1 ≤ credit 1 c [] (Under a j) := by
  have h := node_credit 1 ok
  rwa [Nat.min_eq_left (Nat.two_pow_pos _)] at h

theorem children (c : List Node) (a j : Nat) :
    credit 1 c [] (Under a j) + credit 1 c [] (Under (a+2^j) j) ≤
      credit 1 c [] (Under a (j+1)) := by
  apply split_credit
  · intro v hv
    simp only [Under,Nat.two_pow_succ] at hv ⊢
    exact ⟨hv.1,Nat.le_trans hv.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  · intro v hv
    simp only [Under,Nat.two_pow_succ] at hv ⊢
    rw [←Nat.add_assoc]
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) hv.1,hv.2⟩
  · intro v hv rv
    have p := Nat.two_pow_pos v.ht
    unfold Under Node.stop at hv rv
    omega

/-- At the leaf event making a height-j node derivable for the first
time, one live value is needed in every off-path subtree and one for
the new leaf. The proof uses no assumption on the traversal order. -/
theorem first_leaf {x : Nat} (new : ∀ v ∈ q, v ∈ c ∨ v=⟨x,0⟩)
    (before : ¬Made c [] ⟨a,j⟩) (after : Made q [] ⟨a,j⟩) :
    j+1 ≤ credit 1 q [] (Under a j) := by
  induction j generalizing a with
  | zero => exact one_unit after
  | succ j ih =>
    cases after with
    | read h =>
      rcases h with h|mem|⟨eq,_⟩
      · contradiction
      · rcases new _ mem with old|e
        · exact False.elim (before (from_cache _ old))
        · cases e
      · contradiction
    | join l r =>
      have u := children q a j
      by_cases paid : Made c [] ⟨a,j⟩
      · have lost : ¬Made c [] ⟨a+2^j,j⟩ := fun e => before (.join paid e)
        have v := ih lost r
        have w := one_unit l
        omega
      · have v := ih paid l
        have w := one_unit r
        omega

theorem occupancy (walk : Walk p c q y) (before : ¬Made c [] ⟨a,j⟩)
    (after : Made q [] ⟨a,j⟩) :
    ∃ g : List Node, g.length ≤ p ∧ j+1 ≤ credit 1 g [] (Under a j) ∧
      ∀ v ∈ q, Made g y v := by
  induction walk with
  | free _ ok => exact False.elim (before (push_right ok after))
  | fresh x size ok => exact ⟨_,size,first_leaf ok before after,fun _ h => from_cache _ h⟩
  | @seq c g q y z l r il ir =>
    by_cases earlier : Made g [] ⟨a,j⟩
    · obtain ⟨s,sp,count,output⟩ := il before earlier
      exact ⟨s,sp,count,fun _ h => push_right output (r.sound _ h)⟩
    · obtain ⟨s,sp,count,output⟩ := ir earlier after
      exact ⟨s,sp,count,fun _ h => include_log y (output _ h)⟩

theorem cache_credit (B : Nat) (c : List Node) (P : Node → Prop) :
    credit B c [] P = B * countIn c P := by simp [credit,countIn]

theorem source_len (c : List Node) (P : Node → Prop) :
    credit 1 c [] P ≤ c.length := by
  rw [cache_credit,Nat.one_mul]
  exact List.length_filter_le _ _

def path_list (H x : Nat) : List Node := (List.range H).map (fun j => ⟨sib x j,j⟩)
def image (H x : Nat) (bank : List Node) := path_list H x ++ bank

theorem mem_path {H x} (v : Node) : v ∈ path_list H x ↔ path H x v := by
  obtain ⟨a,j⟩ := v
  simp [path_list,path,eq_comm]

theorem mem_image {H x} (v : Node) : v ∈ image H x c ↔ path H x v ∨ v ∈ c := by
  rw [image,List.mem_append,mem_path]

theorem path_inside {H x j} (c : List Node) (lt : j < H) :
    (⟨sib x j,j⟩ : Node) ∈ image H x c :=
  (mem_image _).mpr (.inl ⟨lt,rfl⟩)

structure Route (H m p T : Nat) where
  bank : Nat → List Node
  size : ∀ i, i < 2^H → (bank i).length ≤ m
  step : ∀ x, x+1 < 2^H →
    ∃ y, Walk p (image H x (bank x)) (image H (x+1) (bank (x+1))) y ∧ y.length ≤ T

end Paths.Space

/-! ## Prefetch -/

namespace Paths.Space
open Flow

variable {H x b k m p a i j : Nat} {c q g : List Node} {y : List Nat}
    {v : Node}

theorem trim (ok : Made (image H x c) y ⟨a,j⟩)
    (exc : ∀ w, path H x w → Under a j w → False) : Made c y ⟨a,j⟩ := by
  induction j generalizing a with
  | zero =>
    cases ok with
    | read h =>
      rcases h with no|mem|l
      · contradiction
      · rcases (mem_image _).mp mem with e|u
        · exact False.elim (exc _ e ⟨Nat.le_refl _,Nat.le_refl _⟩)
        · exact from_cache _ u
      · exact .read (.inr (.inr l))
  | succ j ih =>
    cases ok with
    | read h =>
      rcases h with no|mem|l
      · contradiction
      · rcases (mem_image _).mp mem with e|u
        · exact False.elim (exc _ e ⟨Nat.le_refl _,Nat.le_refl _⟩)
        · exact from_cache _ u
      · exact .read (.inr (.inr l))
    | join l r =>
      apply Derives.join
      · apply ih l
        intro w e h
        apply exc w e
        rw [Under,Nat.two_pow_succ]
        exact ⟨h.1,Nat.le_trans h.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
      · apply ih r
        intro w e h
        apply exc w e
        rw [Under,Nat.two_pow_succ,←Nat.add_assoc]
        exact ⟨Nat.le_trans (Nat.le_add_right _ _) h.1,h.2⟩

theorem avoid (left : x < 2^k) (w : Node) (old : path (k+1) x w) :
    w.lo ≤ 2^k := by
  have e := old.2
  by_cases last : w.ht=k
  · rw [e,last]; simp [sib,Nat.div_eq_of_lt left]
  have lh := old.1
  have u := Machine.sibling_fits left (j:=w.ht) (by omega)
  rw [e]; exact Nat.le_trans (Nat.le_add_right _ _) u

theorem exclude_right (left : x < 2^k) (ji : j < k) (w : Node)
    (old : path (k+1) x w) (hit : region (2^k) j w) : False := by
  have u := avoid left w old
  have h := (fits hit).1
  rw [sib_right (Nat.pow_dvd_pow _ ji)] at h
  have pos := Nat.two_pow_pos j
  omega

theorem precounted (left : x < 2^k) (ji : j < k) (c : List Node) :
    countIn (image (k+1) x c) (region (2^k) j) = countIn c (region (2^k) j) := by
  classical
  unfold image countIn
  rw [List.filter_append]
  have no : (path_list (k+1) x).filter (fun v => decide (region (2^k) j v)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w h
    obtain ⟨mem,e⟩ := List.mem_filter.mp h
    exact exclude_right left ji _ ((mem_path _).mp mem) (of_decide_eq_true e)
  rw [no,List.nil_append]

theorem before_midpoint (bp : 0 < b) (sp : c.length ≤ m)
    (cost : y.length < 2^(b+1)+2^b-1)
    (make : Offers (image (b+1+m+1) (2^(b+1+m)-1) c) y (2^(b+1+m)) 0 (b+1+m)) :
    Stored c (2^(b+1+m)) (b+1) m := by
  have pos := Nat.two_pow_pos (b+1+m)
  have pay : Offers c y (2^(b+1+m)) 0 (b+1+m) := by
    intro j l u
    exact trim (make j l u) (exclude_right (k:=b+1+m) (by omega) (by omega))
  have cap : credit (2^b) c y (slice (2^(b+1+m)) 0 (b+1+m)) ≤ 2^b*m+y.length := by
    apply Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans (List.length_filter_le _ _) sp))
      (List.length_filter_le _ _)
  intro j l u
  by_cases mem : (⟨sib (2^(b+1+m)) j,j⟩ : Node) ∈ c
  · exact mem
  have too := (slice_credit (2^b) pay).2 j (by omega) (by omega)
    (absent_credit b l (pay j (by omega) (by omega)) mem)
  rw [worth_all (b:=b) (.inr rfl)] at too
  have big : 1 < 2^b := Nat.one_lt_two_pow (by omega)
  omega

theorem many_inside (a j b : Nat) (y : List Nat) (g c : List Node)
    (big : b+1 ≤ j)
    (init : countIn c (Under a j) ≤ 1)
    (paid : 2^b + 2^b ≤ credit (2^b) c y (Under a j))
    (peak : j+1 ≤ credit 1 g [] (Under a j)) :
    2^b + (2^b*(b+1)+2^b) ≤ credit (2^b) g y (Under a j) := by
  rw [cache_credit, Nat.one_mul] at peak
  have upper := Nat.mul_le_mul_left (2^b) init
  rw [Nat.mul_one] at upper
  have lower := Nat.mul_le_mul_left (2^b) (show b+1+1 ≤ countIn g (Under a j) by omega)
  rw [Nat.mul_add,Nat.mul_one] at lower
  unfold credit at paid ⊢
  omega

theorem barrier (bp : 0 < b) (level : b+1 ≤ j) (up : j < b+1+m)
    (sp : p ≤ (b+1+m+1)+m) (cost : y.length < 2^(b+1)+2^b-1)
    (pos : x < 2^(b+1+m))
    (extra : Stored q (2^(b+1+m)) (b+1) m)
    (op : Walk p c (image (b+1+m+1) x q) y)
    (few : countIn c (region (2^(b+1+m)) j) ≤ 1) :
    (⟨sib (2^(b+1+m)) j,j⟩ : Node) ∈ c := by
  let r := b+1+m
  let a := 2^r
  let addr := sib a j
  change (⟨addr,j⟩ : Node) ∈ c
  by_cases mem : (⟨addr,j⟩ : Node) ∈ c
  · exact mem
  have nxt : ∀ i, b+1 ≤ i → i < r →
      (⟨sib a i,i⟩ : Node) ∈ image (r+1) x q :=
    fun i l u => (mem_image _).mpr (.inr (extra i l u))
  have final : Made (image (r+1) x q) [] ⟨addr,j⟩ := from_cache _ (nxt _ level up)
  have start : ¬Made c [] ⟨addr,j⟩ := by
    intro ready
    have test := absent_credit 0 (by omega) ready mem
    rw [cache_credit,Nat.pow_zero,Nat.one_mul] at test
    change countIn c (Under addr j) ≤ 1 at few
    omega
  obtain ⟨g,sz,peak,back⟩ := occupancy op start final
  have right : Offers g y a (b+1) m := fun i l u => back _ (nxt i l u)
  have west : Offers g y x 0 r := fun i _ u => back _ (path_inside q (by unfold r at *; omega))
  have east : Made g y ⟨a,r⟩ := by
    have v := back _ (path_inside (j:=r) q (by omega))
    have e : sib x r = a := by simp [sib, Nat.div_eq_of_lt (show x < 2^r from pos),a]
    rwa [e] at v
  have paid := absent_credit b level (op.sound _ (nxt j level up)) mem
  have part := many_inside addr j b y g c level few paid peak
  have high := (collect_credit (2^b) (2^b*(b+1)+2^b)
    (x:=a) (a:=b+1) (d:=m) (c:=g) (y:=y)
    (fun i l u => node_credit (2^b) (right i l u))).2 j level up part
  rw [worth_hi (by omega)] at high
  obtain ⟨low,_,sum⟩ := bounds_one (b:=b) (.inr rfl) pos east west right
  have capacity := Nat.mul_le_mul_left (2^b) (Nat.le_trans sz sp)
  rw [Nat.mul_add, Nat.mul_add (2^b) (b+1+m) 1, Nat.mul_one, Nat.mul_add (2^b) (b+1) m] at capacity
  have gap : 1 < 2^b := Nat.one_lt_two_pow (by omega)
  unfold a r at high
  omega

end Paths.Space

/-! ## Simultaneous -/

namespace Paths.Space
open Flow

variable {H x b k m p i j T : Nat} {c q g : List Node} {y : List Nat}

theorem backwards_step (bp : 0 < b) (len : c.length ≤ m)
    (sp : p ≤ (b+1+m+1)+m) (cost : y.length < 2^(b+1)+2^b-1)
    (pos : x+1 < 2^(b+1+m))
    (extra : Stored q (2^(b+1+m)) (b+1) m)
    (op : Walk p (image (b+1+m+1) x c) (image (b+1+m+1) (x+1) q) y) :
    Stored c (2^(b+1+m)) (b+1) m := by
  let a := 2^(b+1+m)
  have rule : ∀ i, b+1 ≤ i → i < b+1+m → credit 1 c [] (region a i) ≤ 1 →
      (⟨sib a i,i⟩ : Node) ∈ c := by
    intro i l u h
    rw [cache_credit,Nat.one_mul] at h
    have eq := precounted (k:=b+1+m) (x:=x) (by omega) u c
    have mem := barrier bp l u sp cost pos extra op (by rw [eq]; exact h)
    rcases (mem_image _).mp mem with old|ok
    · exact False.elim (exclude_right (k:=b+1+m) (j:=i) (by omega) u _ old
        ⟨Nat.le_refl _,Nat.le_refl _⟩)
    · exact ok
  have each : ∀ i, b+1 ≤ i → i < b+1+m → min 1 (2^i) ≤ credit 1 c [] (region a i) := by
    intro i lo hi
    by_cases few : credit 1 c [] (region a i) ≤ 1
    · exact node_credit 1 (from_cache _ (rule _ lo hi few))
    · omega
  intro i l u
  apply rule i l u
  by_cases many : 1+1 ≤ credit 1 c [] (region a i)
  · have large := (collect_credit 1 1 each).2 _ l u many
    have val : worth 1 (b+1) m = m := by simpa using worth_hi (b:=0) (k:=b+1) (by omega) m
    rw [val] at large
    have mx := source_len c (slice a (b+1) m)
    omega
  · omega

theorem stay (alg : Route (b+1+m+1) m p T) (bp : 0 < b)
    (budget : T < 2^(b+1)+2^b-1)
    (sp : p ≤ b+1+m+1+m) (left : x < 2^(b+1+m)) :
    Stored (alg.bank x) (2^(b+1+m)) (b+1) m := by
  have top := Nat.two_pow_succ (b+1+m)
  generalize gap : 2^(b+1+m) - (x+1) = d
  induction d generalizing x with
  | zero =>
    have h : x+1=2^(b+1+m) := by omega
    obtain ⟨y,op,cl⟩ := alg.step x (by omega)
    have r : Offers (image (b+1+m+1) x (alg.bank x)) y (x+1) 0 (b+1+m) :=
      fun i _ u => op.sound _ (path_inside _ (by omega))
    have sz := alg.size x (by omega)
    exact before_midpoint bp sz (Nat.lt_of_le_of_lt cl budget) (by rw [h] at r; rwa [show 2^(b+1+m)-1=x by omega])
  | succ d ih =>
    obtain ⟨y,op,cl⟩ := alg.step x (by omega)
    exact backwards_step bp (alg.size x (by omega)) sp (Nat.lt_of_le_of_lt cl budget) (by omega)
      (ih (x:=x+1) (by omega) (by omega)) op

/-- Exactly H+m peak nodes cannot meet the leaf deadline. This
relaxation does not charge a temporary slot for a binary merge. -/
theorem peak_lower (alg : Route (b+1+m+1) m p T) (bp : 0 < b)
    (budget : T < 2^(b+1)+2^b-1) (mp : 2 ≤ m) :
    b+1+m+1+m+1 ≤ p := by
  by_cases small : p ≤ b+1+m+1+m
  · let k := b+1
    let a := 2^(b+1+m)
    let n := 2^(k+1)
    have pn : 0 < n := Nat.two_pow_pos _
    have e : n-1+1=n := by omega
    have gap : n+n ≤ a := by
      unfold n a
      rw [←Nat.two_pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have top : 2^(b+1+m+1)=a+a := Nat.two_pow_succ _
    have future := stay (x:=n-1) alg bp budget small (by unfold a at gap; omega)
    obtain ⟨y,op,cl⟩ := alg.step (n-1) (by unfold a at *; omega)
    let c := alg.bank (n-1)
    have haveR : Offers c y a k m := fun i l u => from_cache _ (future i l u)
    have near : Offers c y n 0 (k+1) := by
      intro i _ u
      have m₀ := op.sound _ (path_inside (j:=i) _ (by omega))
      rw [e] at m₀
      apply trim m₀
      intro v old within
      have ge := (fits within).1
      have lt := (fits within).2
      have ij : i+1 ≤ k+1 := by omega
      have d : 2^(i+1) ∣ n := Nat.pow_dvd_pow 2 ij
      rw [sib_right d] at ge lt
      have pp := Nat.two_pow_pos i
      have div : 2^(k+1) ∣ n-1+1 := by rw [e]; exact Nat.dvd_refl _
      have away := Machine.old_away old div (by omega)
      have big : 2^i + 2^i ≤ n := by
        rw [←Nat.two_pow_succ]; exact Nat.pow_le_pow_right (by decide) ij
      rw [e] at away
      change n+n ≤ v.lo at away
      omega
    have t := (slice_credit (2^k) near).1
    have u := (slice_credit (2^k) haveR).1
    rw [worth_all (b:=k) (.inl rfl),Nat.mul_one] at t
    rw [worth_hi (Nat.le_refl _)] at u
    have both : credit (2^k) c y (slice n 0 (k+1)) + credit (2^k) c y (slice a k m) ≤
        2^k*c.length+y.length := by
      rw [←all_credit]
      apply split_credit (fun _ _ => trivial) (fun _ _ => trivial)
      rintro v ⟨i,_,lt,hit⟩ right
      have hi := (fits hit).2
      have ij : i+1 ≤ k+1 := by omega
      rw [sib_right (Nat.pow_dvd_pow _ ij)] at hi
      have big : 2^i+2^i ≤ n := by
        rw [←Nat.two_pow_succ]; exact Nat.pow_le_pow_right (by decide) ij
      have lo : a+2^k ≤ v.lo := east_of right
      change v.lo < n+2^i+2^i at hi
      rw [Nat.add_assoc] at hi
      exact Nat.not_le_of_gt hi (Nat.le_trans (Nat.add_le_add_left big n)
        (Nat.le_trans gap (Nat.le_trans (Nat.le_add_right _ _) lo)))
    have sz : c.length ≤ m := alg.size (n-1) (by omega)
    have cap := Nat.mul_le_mul_left (2^k) sz
    have pp : 1 < 2^k := Nat.one_lt_two_pow (by omega)
    change T < 2^k+2^b-1 at budget
    have eq : 2^k = 2^b+2^b := Nat.two_pow_succ _
    omega
  · omega

end Paths.Space

/-! ## Transfer -/

namespace Paths.Space
open Flow Machine
variable {p S N H x m l f d : Nat} {s z : State} {g u : Slots Node}
  {c q : List Node} {v : Node} {y : List Nat}

def cells (g : Slots Node) (i n : Nat) := List.ofFn (fun j : Fin n => g (i+j))
def board (S : Nat) (s : State) (pad : List Node) := s.acc :: (cells s.mem 0 S ++ pad)

@[simp] theorem cells_len (g : Slots Node) (i n : Nat) : (cells g i n).length = n := by
  simp [cells]

@[simp] theorem board_len (s : State) (S : Nat) (pad : List Node) :
    (board S s pad).length = S+pad.length+1 := by simp [board]

@[simp] theorem image_len (H x : Nat) (c : List Node) :
    (image H x c).length = H+c.length := by simp [image,path_list]

theorem in_cells {i n : Nat} :
    v ∈ cells g i n ↔ ∃ j, i ≤ j ∧ j < i+n ∧ v=g j := by
  rw [cells,List.mem_ofFn]
  constructor
  · rintro ⟨j,e⟩; exact ⟨i+j,by omega,by omega,e.symm⟩
  · rintro ⟨j,a,b,rfl⟩
    exact ⟨⟨j-i,by omega⟩,congrArg g (Nat.add_sub_of_le a)⟩

theorem at_zero {n : Nat} : v ∈ cells g 0 n ↔ ∃ j < n, v = g j := by
  simp [in_cells]

theorem in_board (v : Node) :
    v ∈ board S s c ↔ v=s.acc ∨ (∃ j < S, v=s.mem j) ∨ v ∈ c := by
  simp only [board,List.mem_cons,List.mem_append,at_zero]

theorem copy_walk (le : q.length ≤ p) (sub : ∀ w ∈ q, w ∈ c) : Walk p c q [] :=
  .free le (fun _ h => from_cache _ (sub _ h))

theorem frame_walk (op : Exec S N s z l f) (pad : List Node)
    (cap : S+pad.length+1 ≤ p) :
    ∃ y : List Nat, Walk p (board S s pad) (board S z pad) y ∧ y.length=l := by
  induction op with
  | idle t =>
    exact ⟨[],copy_walk (by simpa only [board_len]) (fun _ h => h),rfl⟩
  | @leaf t x hx =>
    refine ⟨[x],.fresh x (by rwa [board_len]) ?_,rfl⟩
    intro w h
    rcases (in_board _).mp h with e|u
    · exact .inr e
    · exact .inl ((in_board _).mpr (.inr u))
  | @load t i hi =>
    refine ⟨[],copy_walk (by rwa [board_len]) ?_,rfl⟩
    intro w h
    apply (in_board _).mpr
    rcases (in_board _).mp h with e|u
    · exact .inr (.inl ⟨i,hi,e⟩)
    · exact .inr u
  | @store t i hi =>
    refine ⟨[],copy_walk (by rwa [board_len]) ?_,rfl⟩
    intro w h
    apply (in_board _).mpr
    rcases (in_board _).mp h with e|⟨j,hj,e⟩|mem
    · exact .inl e
    · by_cases same : j=i
      · subst j; rw [saved] at e; exact .inl e
      · rw [other _ same] at e
        exact .inr (.inl ⟨_,hj,e⟩)
    · exact .inr (.inr mem)
  | @merge t i a j hi left right =>
    refine ⟨[],.free (by rwa [board_len]) ?_,rfl⟩
    intro w h
    rcases (in_board _).mp h with rfl|u
    · apply Derives.join
      · exact from_cache _ ((in_board _).mpr (.inr (.inl ⟨i,hi,left.symm⟩)))
      · exact from_cache _ ((in_board _).mpr (.inl right.symm))
    · exact from_cache _ ((in_board _).mpr (.inr u))
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨a,h,l₁⟩ := ih₁
    obtain ⟨b,k,l₂⟩ := ih₂
    exact ⟨_,h.seq k,by rw [List.length_append,l₁,l₂]⟩

theorem via_walk {a b : List Node} (walk : Walk p a b y)
    (ca : a.length ≤ p) (cq : q.length ≤ p)
    (init : ∀ v ∈ a, v ∈ c) (out : ∀ v ∈ q, v ∈ b) : Walk p c q y := by
  have op := ((copy_walk ca init).seq walk).seq (copy_walk cq out)
  simpa using op

theorem pack_cells {before : State} (h : d < H) (eq : Frame d before s)
    (v : Node) (pad : List Node) :
    v ∈ board d s (cells before.mem (d+1) (H-(d+1)) ++ pad) ↔
    v ∈ cells (pack d s) 0 H ++ pad := by
  rw [in_board,List.mem_append,List.mem_append,in_cells,at_zero]
  constructor
  · rintro (e|⟨j,l,e⟩|⟨j,l,u,e⟩|mem)
    · exact .inl ⟨d,h,by rw [pack,saved,e]⟩
    · exact .inl ⟨j,by omega,by rw [pack,other _ (by omega),e]⟩
    · exact .inl ⟨j,by omega,by rw [pack,other _ (by omega),eq _ (by omega),e]⟩
    · exact .inr mem
  · rintro (⟨j,l,e⟩|mem)
    · unfold pack at e
      rcases Nat.lt_trichotomy j d with lo|same|hi
      · rw [other _ (by omega)] at e; exact .inr (.inl ⟨_,lo,e⟩)
      · subst j; rw [saved] at e; exact .inl e
      · rw [other _ (by omega),eq _ (by omega)] at e
        exact .inr (.inr (.inl ⟨j,hi,by omega,e⟩))
    · exact .inr (.inr (.inr mem))

theorem strict_walk (op : Strict H g u l f) (pad : List Node) (cap : H+pad.length ≤ p) :
    ∃ y : List Nat, Walk p (cells g 0 H ++ pad) (cells u 0 H ++ pad) y ∧ y.length=l := by
  induction op with
  | idle t =>
    exact ⟨[],copy_walk (by rwa [List.length_append,cells_len]) (fun _ h => h),rfl⟩
  | @phase d s z l f h e =>
    obtain ⟨a,w,sz⟩ := frame_walk e (cells s.mem (d+1) (H-(d+1)) ++ pad)
      (p:=p) (by rw [List.length_append,cells_len]; omega)
    refine ⟨a,via_walk w (by rw [board_len,List.length_append,cells_len]; omega)
      (by rw [List.length_append,cells_len]; exact cap) ?_ ?_,sz⟩
    · exact fun v => (pack_cells (before:=s) (s:=s) h (fun _ _ => rfl) v pad).mp
    · exact fun v => (pack_cells h e.frame v pad).mpr
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨a,h,l₁⟩ := ih₁
    obtain ⟨b,k,l₂⟩ := ih₂
    exact ⟨_,h.seq k,by rw [List.length_append,l₁,l₂]⟩

end Paths.Space

/-! ## Route -/

namespace Paths.Space
open Flow Machine

variable {p S H x m l f T U k : Nat} {s z : State} {c q : List Node} {y : List Nat}

theorem board_path (ok : View s H x) (m : Nat) (v : Node) :
    v ∈ board (H+m) s [] ↔ v = s.acc ∨ v ∈ image H x (cells s.mem H m) := by
  rw [in_board,mem_image,in_cells]
  constructor
  · rintro (e|⟨j,hj,e⟩|h)
    · exact .inl e
    · by_cases low : j<H
      · rw [ok j low] at e
        exact .inr (.inl (by rw [e]; exact ⟨low,rfl⟩))
      · exact .inr (.inr ⟨_,by omega,hj,e⟩)
    · contradiction
  · rintro (e|⟨lt,eq⟩|⟨j,_,hj,e⟩)
    · exact .inl e
    · exact .inr (.inl ⟨v.ht,by omega,by rw [ok _ lt,←eq]⟩)
    · exact .inr (.inl ⟨_,hj,e⟩)

theorem visible_walk (op : Exec (H+m) (2^H) (cold s) z l f)
    (pos : 0 < H) (old : View s H x) (view : View z H (x+1)) (cap : H+m+1 ≤ p) :
    ∃ y, Walk p (image H x (cells s.mem H m)) (image H (x+1) (cells z.mem H m)) y ∧
      y.length=l := by
  obtain ⟨y,w,e⟩ := frame_walk op [] (p:=p) (by simpa using cap)
  refine ⟨y,via_walk w (by simpa using cap) (by rw [image_len,cells_len]; omega) ?_ ?_,e⟩
  · intro v hv
    have prev : View (cold s) H x := old
    rcases (board_path prev m v).mp hv with a|b
    · change v=s.mem 0 at a
      rw [a,old 0 pos]
      exact path_inside _ pos
    · exact b
  · exact fun v h => (board_path view m v).mpr (.inr h)

theorem route_of_online (pos : 0 < H) (cap : H+m+1 ≤ p) (alg : Online H m T U) :
    Nonempty (Route H m p T) := by
  let zero : State := ⟨fun _ => ⟨0,0⟩,⟨0,0⟩⟩
  obtain ⟨s,_,_,_,g⟩ := alg.boot zero
  have advance : ∀ (x : Nat) (t : State), ∃ v : State, x+1 < 2^H → alg.good x t →
      alg.good (x+1) v ∧ ∃ y, Walk p (image H x (cells t.mem H m))
        (image H (x+1) (cells v.mem H m)) y ∧ y.length ≤ T := by
    intro x t
    by_cases ok : x+1 < 2^H ∧ alg.good x t
    · obtain ⟨v,_,_,e,cost,_,q⟩ := alg.advance x t ok.1 ok.2
      obtain ⟨y,w,len⟩ := visible_walk e pos (alg.visible _ _ (by omega) ok.2)
        (alg.visible _ _ ok.1 q) cap
      exact ⟨v,fun _ _ => ⟨q,y,w,by omega⟩⟩
    · exact ⟨zero,fun a b => False.elim (ok ⟨a,b⟩)⟩
  let pick (x : Nat) (t : State) := Classical.choose (advance x t)
  let run := Nat.rec (motive:=fun _ => State) s pick
  have good : ∀ x, x < 2^H → alg.good x (run x) := by
    intro x lt
    induction x with
    | zero => exact g
    | succ x ih => exact (Classical.choose_spec (advance x (run x)) lt (ih (by omega))).1
  refine ⟨⟨fun x => cells (run x).mem H m,fun x _ => by simp,?_⟩⟩
  intro x inside
  exact (Classical.choose_spec (advance x (run x)) inside (good x (by omega))).2

theorem last_size (op : Walk p c q y) : q.length ≤ p := by
  induction op with
  | free s _ => exact s
  | fresh _ s _ => exact s
  | seq _ _ _ hi => exact hi

/-- At the resident leaf cap, all m slots are required at the cut.
This counts actual survivors and permits arbitrary extra workspace. -/
theorem retained_minimum {r : Nat} (kp : 0 < k) (alg : Route (k+m+1) r p T)
    (upper : T < 2^(k+1)) :
    m ≤ (alg.bank (2^(k+m)-1)).length := by
  let a := 2^(k+m)
  let H := k+m+1
  have pos : 1 < a := Nat.one_lt_two_pow (by omega)
  have top : 2^H=a+a := Nat.two_pow_succ _
  have e : a-1+1=a := by omega
  obtain ⟨y,w,lim⟩ := alg.step (a-1) (by change _<2^H; omega)
  by_cases enough : m ≤ (alg.bank (a-1)).length
  · exact enough
  have mp : 0 < m := by omega
  let c := alg.bank (a-1)
  have gen : ∀ v, east (k+m) v → Derives (Supply (west (k+m)) c y) v := by
    intro v req
    have inside := midpoint_new req
    rw [e] at w
    have out := w.sound _ ((mem_image _).mpr (.inl inside))
    apply Derives.mono _ out
    intro u input
    rcases input with no|mem|leaf
    · contradiction
    · rcases (mem_image _).mp mem with old|extra
      · exact .inl (midpoint_old old)
      · exact .inr (.inl extra)
    · exact .inr (.inr leaf)
  have h : (k+1)+(m-1)=k+m := by omega
  have bad := resident_lower (k+1) (m-1) c y (by unfold c; omega) (by rw [h]; exact gen)
  omega

theorem peak_at_least (kp : 0 < k) (alg : Route (k+m+1) m p (2^k)) : k+m+1+m ≤ p := by
  have target := retained_minimum kp alg (by rw [Nat.two_pow_succ]; have := Nat.two_pow_pos k; omega)
  have pos : 1 < 2^(k+m) := Nat.one_lt_two_pow (by omega)
  have top := Nat.two_pow_succ (k+m)
  obtain ⟨y,w,_⟩ := alg.step (2^(k+m)-2) (by omega)
  have fin := last_size w
  rw [image_len,show 2^(k+m)-2+1=2^(k+m)-1 by omega] at fin
  omega

theorem exact_retention {r : Nat} (kp : 0 < k) (small : m < 2^k)
    (low : 2^k ≤ T) (upper : T < 2^(k+1)) :
    (∃ p, Nonempty (Route (k+m+1) r p T)) ↔ m ≤ r := by
  constructor
  · rintro ⟨p,⟨a⟩⟩
    have t := retained_minimum kp a upper
    exact Nat.le_trans t (a.size _ (by have := Nat.two_pow_pos (k+m); rw [Nat.two_pow_succ]; omega))
  · intro ge
    cases k with
    | zero => omega
    | succ b =>
      obtain ⟨p⟩ := route_of_online (by unfold RealTime.height; omega)
        (Nat.le_refl _) (device b m T _ small low (Nat.le_refl _))
      exact ⟨_,⟨⟨p.bank,fun x a => Nat.le_trans (p.size x a) ge,p.step⟩⟩⟩

end Paths.Space

/-! ## Extrema -/

namespace Paths.Space
open Flow Machine

variable {H x k t d m p : Nat} {g : Slots Node}

theorem partial_strict (inside : x+1 < 2^H) (prev : Shows g H x) (ht : t < H)
    (w : 2^t ∣ x+1) (no : ¬2^(t+1) ∣ x+1) (lo : d ≤ t) :
    ∃ z, Strict H g z (2^d) (t+(2^d-1-d)) ∧
      ∀ j < H, (j < d ∨ t ≤ j) → z j = ⟨sib (x+1) j,j⟩ := by
  have old : View (aliasAt g t) H x := prev
  have first := Strict.phase ht (fold_exec (by omega) (Nat.le_refl t) old (by omega) w)
  rw [pack_alias] at first
  let u : State := ⟨g,⟨x+1-2^t,t⟩⟩
  obtain ⟨z,op,low,high⟩ := strict_rebuild (pack t u) inside (by omega : d ≤ H)
  have h := first.seq op
  have gap := pow_gap d
  rw [show 1+(2^d-1)=2^d by omega] at h
  refine ⟨z,h,?_⟩
  intro j hj l
  by_cases a : j<d
  · exact low _ a
  by_cases same : j=t
  · subst j
    rw [high _ (by omega),pack,saved]
    have q := sib_left w no
    change Node.mk (x+1-2^t) t = _
    congr 1; omega
  · rw [high _ (by omega),pack,other _ (by omega),regular no (by omega : t < j)]
    exact prev _ hj

def static_bank (k m : Nat) : List Node := List.replicate m ⟨2^(k+1)+2^k,k⟩

theorem short_route (sm : m ≤ 1) (sp : k+m+1+m ≤ p) :
    Nonempty (Route (k+m+1) m p (2^k)) := by
  let c := static_bank k m
  have len : c.length=m := by simp [c,static_bank]
  refine ⟨⟨fun _ => c,fun _ _ => Nat.le_of_eq len,?_⟩⟩
  intro x inside
  obtain ⟨t,ht,w,no⟩ := last_change (by omega) inside
  let g : Slots Node := fun j => ⟨sib x j,j⟩
  obtain ⟨z,run,values⟩ := partial_strict inside (g:=g) (fun _ _ => rfl)
    ht w no (Nat.min_le_right k t)
  obtain ⟨y,walk,bill⟩ := strict_walk run c (p:=p) (by rw [len]; exact sp)
  refine ⟨y,via_walk walk (by rw [List.length_append,cells_len,len]; exact sp)
    (by rw [image_len,len]; exact sp) ?_ ?_,by rw [bill]; exact Nat.pow_le_pow_right (by decide) (Nat.min_le_left k t)⟩
  · intro v hv
    rw [List.mem_append,at_zero] at hv
    rcases hv with ⟨j,jh,rfl⟩|mem
    · exact path_inside _ jh
    · exact (mem_image _).mpr (.inr mem)
  · intro v hv
    rw [List.mem_append,at_zero]
    rcases (mem_image _).mp hv with ⟨jh,eq⟩|mem
    · by_cases outside : v.ht < min k t ∨ t ≤ v.ht
      · exact .inl ⟨v.ht,jh,by rw [values _ jh outside,←eq]⟩
      · have jt : v.ht+1 ≤ t := by omega
        have div := Nat.dvd_trans (Nat.pow_dvd_pow 2 jt) w
        obtain ⟨em,ej,ex⟩ := one_future sm inside (by omega) div
        have same : v = ⟨2^(k+1)+2^k,k⟩ := by
          rw [sib_right div,ej,ex] at eq
          exact (show v=⟨v.lo,v.ht⟩ by rfl).trans (by rw [eq,ej])
        right; unfold c static_bank; rw [same,em]; simp
    · exact .inr mem

/-- The strict and single-reserve cases are the only exceptions to
the extra simultaneous slot at the optimum resident leaf deadline. -/
def minPeak (H m : Nat) := H+m+(if m ≤ 1 then 0 else 1)

theorem exact_peak (kp : 0 < k) (small : m < 2^k) (p : Nat) :
    Nonempty (Route (k+m+1) m p (2^k)) ↔ minPeak (k+m+1) m ≤ p := by
  unfold minPeak
  by_cases tiny : m ≤ 1
  · rw [ite_eq_left tiny,Nat.add_zero]
    constructor
    · rintro ⟨alg⟩; exact peak_at_least kp alg
    · exact short_route tiny
  · rw [ite_eq_right tiny]
    cases k with
    | zero => omega
    | succ b =>
      have bp : 0 < b := by
        by_cases e : b=0
        · subst b; simp at small; omega
        · omega
      constructor
      · rintro ⟨alg⟩; exact peak_lower alg bp (by have : 1 < 2^b := Nat.one_lt_two_pow (by omega); omega) (by omega)
      · intro h
        exact route_of_online (by omega) h
          (device b m _ _ small (Nat.le_refl _) (Nat.le_refl _))

theorem peak20 (p : Nat) : Nonempty (Route 20 15 p 16) ↔ 36 ≤ p :=
  exact_peak (k:=4) (m:=15) (by decide) (by decide) p

end Paths.Space

/-! ## InArray -/

namespace Paths.Space
open Flow Machine RealTime

variable {x p b m k : Nat}

def reserve (b m x : Nat) := cells (bank b m x) 0 m
def authentic (x : Nat) (j : Nat) : Node := ⟨sib x j,j⟩

@[simp] theorem reserve_len (b m x : Nat) : (reserve b m x).length=m := cells_len _ _ _

theorem simple_copy (small : m < 2^(b+1)) (inside : x+1 < 2^(height b m))
    (same : elapsed b m (x+1) = elapsed b m x) (sp : height b m+m ≤ p) :
    ∃ y, Walk p (image (height b m) x (reserve b m x))
      (image (height b m) (x+1) (reserve b m (x+1))) y ∧ y.length ≤ 2^(b+1) := by
  let c := reserve b m x
  have len : c.length=m := reserve_len _ _ _
  have eq : reserve b m (x+1) = c := by unfold c reserve bank; rw [same]
  rw [eq]
  obtain ⟨t,ht,w,no⟩ := last_change (by omega) inside
  obtain ⟨z,run,values⟩ := partial_strict inside (g:=authentic x) (fun _ _ => rfl)
    ht w no (Nat.min_le_right (b+1) t)
  obtain ⟨y,walk,bill⟩ := strict_walk run c (p:=p) (by rw [len]; exact sp)
  refine ⟨y,via_walk walk (by rw [List.length_append,cells_len,len]; exact sp)
    (by rw [image_len,len]; exact sp) ?_ ?_,by rw [bill]; exact Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)⟩
  · intro v hv
    rw [List.mem_append,at_zero] at hv
    rcases hv with ⟨j,jh,rfl⟩|mem
    · exact path_inside _ jh
    · exact (mem_image _).mpr (.inr mem)
  · intro v hv
    rw [List.mem_append,at_zero]
    rcases (mem_image _).mp hv with ⟨jh,eqv⟩|mem
    · by_cases outside : v.ht < min (b+1) t ∨ t ≤ v.ht
      · exact .inl ⟨v.ht,jh,by rw [values _ jh outside,←eqv]⟩
      · have jt : v.ht+1 ≤ t := by omega
        have div := Nat.dvd_trans (Nat.pow_dvd_pow 2 jt) w
        have high : b+1 ≤ v.ht := by omega
        obtain ⟨i,hi,e⟩ := ready_right inside (by omega) high div
        rw [←due_no_write small high div] at e
        rw [sib_right div] at eqv
        exact .inr (at_zero.mpr ⟨i,hi,by rw [e,←eqv]⟩)
    · exact .inr mem

/-- On a service round use cell b as the accumulator of the chunk
and of the bank insertion. All k=b+1 low slots are rebuilt afterwards. -/
theorem tick_without_scratch (inside : x+1 < 2^(height b m))
    (hm : 0 < m) (non : ¬ 2^(b+1) ∣ x+1)
    (adv : elapsed b m (x+1) = elapsed b m x + 1) (sp : height b m+m ≤ p) :
    ∃ y, Walk p (image (height b m) x (reserve b m x))
      (image (height b m) (x+1) (reserve b m (x+1))) y ∧
      y.length = 2^(b+1)+2^b-1 := by
  let H := height b m
  let s : State := ⟨(fun i => if i < b then authentic x i else bank b m x (i-b)),
    authentic x b⟩
  let pad := cells (authentic x) (b+1) (m+1)
  have mx : Matches s b m (bank b m x) := by
    intro j _
    simp [s, Nat.not_lt_of_le (Nat.le_add_right b j)]
  obtain ⟨z,f,op,_,bank',_⟩ := tick_at (Nat.le_refl b) hm adv mx
  have lim : b+m+pad.length+1 ≤ p := by
    unfold pad; rw [cells_len]; unfold height at sp; omega
  obtain ⟨y,w,len⟩ := frame_walk op pad lim
  let g : Slots Node := fun j => if j<b+1 then z.acc else authentic (x+1) j
  obtain ⟨v,e,low,fr⟩ := strict_rebuild g inside (by unfold height; omega : b+1 ≤ height b m)
  let c := reserve b m (x+1)
  have cs : c.length=m := reserve_len _ _ _
  obtain ⟨u,d,sz⟩ := strict_walk e c (p:=p) (by rw [cs]; exact sp)
  have first : Walk p (image H x (reserve b m x)) (cells g 0 H ++ c) y := by
    apply via_walk w (by rw [board_len]; exact lim)
      (by rw [List.length_append,cells_len,cs]; exact sp)
    · intro a h
      rcases (in_board _).mp h with rfl|⟨j,lt,rfl⟩|mem
      · exact path_inside _ (by unfold H height; omega : b < H)
      · simp only [s]
        split
        · exact path_inside _ (by unfold H height; omega : j < H)
        · exact (mem_image _).mpr (.inr (at_zero.mpr ⟨j-b,by omega,rfl⟩))
      · obtain ⟨j,_,hi,rfl⟩ := in_cells.mp mem
        exact path_inside _ (by unfold H height; omega : j < H)
    · intro a h
      rw [List.mem_append,at_zero] at h
      apply (in_board _).mpr
      rcases h with ⟨j,jh,rfl⟩|mem
      · unfold g
        split
        · exact .inl rfl
        · rename_i ge
          have lt : b+1 ≤ j := by omega
          have no : ¬2^j ∣ x+1 := fun u => non (Nat.dvd_trans (Nat.pow_dvd_pow _ lt) u)
          right; right; apply in_cells.mpr
          exact ⟨j,lt,by unfold H height at jh; omega,by unfold authentic; rw [stable no]⟩
      · obtain ⟨j,hi,rfl⟩ := at_zero.mp mem
        exact .inr (.inl ⟨b+j,by omega,(bank' j hi).symm⟩)
  have last : Walk p (cells v 0 H ++ c) (image H (x+1) c) [] := by
    apply copy_walk (by rw [image_len,cs]; exact sp)
    intro a hv
    rw [List.mem_append,at_zero]
    rcases (mem_image _).mp hv with ⟨jh,eq⟩|mem
    · left; refine ⟨a.ht,jh,?_⟩
      by_cases lt : a.ht < b+1
      · rw [low a.ht lt,←eq]
      · rw [fr _ (by omega)]
        simp only [g,ite_eq_right lt,authentic,←eq]
    · exact .inr mem
  have pos := Nat.two_pow_pos (b+1)
  exact ⟨_,(first.seq d).seq last,by simp only [List.length_append,List.length_nil,len,sz]; omega⟩

end Paths.Space

/-! ## Curve -/

namespace Paths.Space
open RealTime Machine

variable {k b m H T U r p : Nat}

def adjust (a : Route H r p T) (slots : r ≤ m) (time : T ≤ U) : Route H m p U where
  bank := a.bank
  size i hi := Nat.le_trans (a.size i hi) slots
  step x inside := by
    obtain ⟨y,w,c⟩ := a.step x inside
    exact ⟨y,w,Nat.le_trans c time⟩

/-- A peak budget is the sole space constraint. The number of retained
extra cells can be any value fitting under it. -/
def Fits (H p T : Nat) := ∃ r, H+r ≤ p ∧ Nonempty (Route H r p T)

theorem no_scratch (small : m < 2^(b+1)) (space : height b m+m ≤ p)
    (budget : 2^(b+1)+2^b-1 ≤ T) : Nonempty (Route (height b m) m p T) := by
  refine ⟨⟨reserve b m,fun _ _ => Nat.le_of_eq (reserve_len _ _ _),?_⟩⟩
  intro x inside
  rcases elapsed_step small x with same|⟨hm,non,adv⟩
  · obtain ⟨y,w,cl⟩ := simple_copy small inside same space
    have pos := Nat.two_pow_pos b
    exact ⟨y,w,by omega⟩
  · obtain ⟨y,w,cl⟩ := tick_without_scratch inside hm non adv space
    exact ⟨y,w,by omega⟩

theorem positive_base (small : m < 2^(b+1)) (large : 2 ≤ m) : 0 < b := by
  by_cases e : b=0
  · subst b; simp at small; omega
  · omega

/-- Full resident peak trade-off within one dyadic interval.
The lower bound even permits unlimited free computation between
consecutive leaf events. -/
theorem peak_curve (small : m < 2^(b+1))
    (low : 2^(b+1) ≤ T) (high : T < 2^(b+1+1)) (p : Nat) :
    Fits (height b m) p T ↔
      height b m+m ≤ p ∧
        (m ≤ 1 ∨ height b m+m+1 ≤ p ∨ 2^(b+1)+2^b-1 ≤ T) := by
  constructor
  · rintro ⟨r,cap,⟨a⟩⟩
    have ge : m ≤ r := (exact_retention (by omega) small low high).mp ⟨p,⟨a⟩⟩
    refine ⟨by omega,?_⟩
    by_cases tiny : m ≤ 1
    · exact .inl tiny
    by_cases extra : height b m+m+1 ≤ p
    · exact .inr (.inl extra)
    by_cases large : 2^(b+1)+2^b-1 ≤ T
    · exact .inr (.inr large)
    have ap := adjust a (by omega : r ≤ m) (Nat.le_refl _)
    have bad := peak_lower ap (positive_base small (by omega)) (by omega) (by omega)
    unfold height at extra
    omega
  · rintro ⟨space,more⟩
    refine ⟨m,space,?_⟩
    rcases more with tiny|extra|time
    · obtain ⟨a⟩ := short_route (k:=b+1) tiny space
      exact ⟨adjust a (Nat.le_refl _) low⟩
    · exact route_of_online (by unfold height; omega) extra (device b m T _ small low (Nat.le_refl _))
    · exact no_scratch small space time

theorem tight_time (small : m < 2^(b+1)) (large : 2 ≤ m) (T : Nat) :
    Fits (height b m) (height b m+m) T ↔ 2^(b+1)+2^b-1 ≤ T := by
  constructor
  · rintro ⟨r,cap,⟨a⟩⟩
    have ap := adjust a (by omega : r ≤ m) (Nat.le_refl _)
    by_cases t : 2^(b+1)+2^b-1 ≤ T
    · exact t
    have bad := peak_lower ap (positive_base small large) (by omega) large
    unfold height at bad
    omega
  · intro budget
    exact ⟨_,Nat.le_refl _,no_scratch small (Nat.le_refl _) budget⟩

theorem tight20 (T : Nat) : Fits 20 35 T ↔ 23 ≤ T :=
  tight_time (b:=3) (m:=15) (by decide) (by decide) T

end Paths.Space

/-! ## FlatSlots -/

/-! A single array of node values. A copy overwrites its destination,
a fresh leaf occupies its destination before any merge, and a merge
overwrites its right child. There is no external accumulator or
simultaneous permutation instruction. -/

namespace Paths.ArrayCode
open Machine Space RealTime

def write {α} (g : Slots α) (i : Nat) (v : α) : Slots α :=
  fun j => if j=i then v else g j

@[simp] theorem at_write {α} (g : Slots α) (i : Nat) (v : α) :
    write g i v i = v := by simp [write]

theorem away {α} {i j : Nat} {v : α} {g : Slots α} (h : j ≠ i) :
    write g i v j = g j := by simp [write,h]

inductive Moves (S N : Nat) : Slots Node → Slots Node → Nat → Nat → Prop
  | idle (g) : Moves S N g g 0 0
  | leaf (g) {d a} : d < S → a < N → Moves S N g (write g d ⟨a,0⟩) 1 0
  | copy (g) {i d} : i < S → d < S → Moves S N g (write g d (g i)) 0 0
  | combine {g i d a j} : i < S → d < S → g i = ⟨a,j⟩ → g d = ⟨a+2^j,j⟩ →
      Moves S N g (write g d ⟨a,j+1⟩) 0 1
  | seq {g h u l f l' f'} : Moves S N g h l f → Moves S N h u l' f' →
      Moves S N g u (l+l') (f+f')

inductive Command where
  | leaf (d a : Nat)
  | copy (i d : Nat)
  | combine (i d a j : Nat)

def legal (S N : Nat) : Command → Prop
  | .leaf d a => d < S ∧ a < N
  | .copy i d | .combine i d _ _ => i < S ∧ d < S

def leaves : Command → Nat
  | .leaf _ _ => 1
  | _ => 0

def merges : Command → Nat
  | .combine _ _ _ _ => 1
  | _ => 0

def execute {α : Type} (L : Labels α) (g : Slots α) : Command → Slots α
  | .leaf d a => write g d (L.val a 0)
  | .copy i d => write g d (g i)
  | .combine i d a j => write g d (L.merge a j (g i) (g d))

def erase {α : Type} (L : Labels α) (g : Slots Node) := fun i => label L (g i)

theorem write_erase {α : Type} (L : Labels α) (g : Slots Node) (d : Nat) (v : Node) :
    erase L (write g d v) = write (erase L g) d (label L v) := by
  funext i
  by_cases h : i=d <;> simp [erase,write,h]

variable {S N l f p : Nat} {g h : Slots Node}

theorem commands (run : Moves S N g h l f) :
    ∃ code : List Command, (∀ cmd ∈ code, legal S N cmd) ∧
      (code.map leaves).sum = l ∧ (code.map merges).sum = f ∧
      ∀ (α : Type) (L : Labels α),
        code.foldl (execute L) (erase L g) = erase L h := by
  induction run with
  | idle _ => exact ⟨[],by simp,rfl,rfl,fun _ _ => rfl⟩
  | @leaf g d a hd ha =>
    refine ⟨[.leaf d a],by simp [legal,hd,ha],rfl,rfl,?_⟩
    intro α L
    exact (write_erase L g d ⟨a,0⟩).symm
  | @copy g i d hi hd =>
    refine ⟨[.copy i d],by simp [legal,hi,hd],rfl,rfl,?_⟩
    intro α L
    exact (write_erase L g d (g i)).symm
  | @combine g i d a j hi hd left right =>
    refine ⟨[.combine i d a j],by simp [legal,hi,hd],rfl,rfl,?_⟩
    intro α L
    simp only [List.foldl_cons,List.foldl_nil,execute,write_erase,erase,left,right,label,L.law]
  | seq _ _ a b =>
    obtain ⟨s,h₁,l₁,f₁,e₁⟩ := a
    obtain ⟨t,h₂,l₂,f₂,e₂⟩ := b
    refine ⟨s++t,?_,by simp [l₁,l₂],by simp [f₁,f₂],?_⟩
    · intro cmd mem
      rcases List.mem_append.mp mem with x|x
      · exact h₁ _ x
      · exact h₂ _ x
    · intro α L
      rw [List.foldl_append,e₁,e₂]

theorem moves_walk (run : Moves S N g h l f) (sp : S ≤ p) :
    ∃ y, Walk p (cells g 0 S) (cells h 0 S) y ∧ y.length=l := by
  induction run with
  | idle g => exact ⟨[],copy_walk (by rwa [cells_len]) (fun _ x => x), rfl⟩
  | @leaf g d a hd ha =>
    refine ⟨[a],.fresh a (by rwa [cells_len]) ?_,rfl⟩
    intro w mem
    obtain ⟨i,hi,rfl⟩ := at_zero.mp mem
    by_cases hit : i=d
    · exact .inr (by rw [hit,at_write])
    · exact .inl (at_zero.mpr ⟨_,hi,away hit⟩)
  | @copy g i d hi hd =>
    refine ⟨[],copy_walk (by rwa [cells_len]) ?_,rfl⟩
    intro w mem
    obtain ⟨j,hj,rfl⟩ := at_zero.mp mem
    by_cases hit : j=d
    · exact at_zero.mpr ⟨_,hi,by rw [hit,at_write]⟩
    · exact at_zero.mpr ⟨_,hj,away hit⟩
  | @combine g i d a j hi hd left right =>
    refine ⟨[],.free (by rwa [cells_len]) ?_,rfl⟩
    intro w mem
    obtain ⟨u,hu,rfl⟩ := at_zero.mp mem
    by_cases hit : u=d
    · rw [hit,at_write]
      exact .join (from_cache _ (at_zero.mpr ⟨_,hi,left.symm⟩))
        (from_cache _ (at_zero.mpr ⟨_,hd,right.symm⟩))
    · exact from_cache _ (at_zero.mpr ⟨_,hu,away hit⟩)
  | seq _ _ a b =>
    obtain ⟨u,h₁,l₁⟩ := a
    obtain ⟨v,h₂,l₂⟩ := b
    exact ⟨_,h₁.seq h₂,by rw [List.length_append,l₁,l₂]⟩

end Paths.ArrayCode

/-! ## Wiring -/

/-! Compile the accumulator machine to a fixed wiring of physical cells.
Unaddressed cells survive with their original contents. -/

namespace Paths.ArrayCode
open Machine

structure Wiring (S d : Nat) where
  acc : Nat
  loc : Nat → Nat
  bound : acc < S
  fits : ∀ i < d, loc i < S
  sep : ∀ i < d, loc i ≠ acc
  inj : ∀ i < d, ∀ j < d, loc i = loc j → i = j

variable {S d l f N H : Nat} {g u : Slots Node} {s z : State}

def Realizes (w : Wiring S d) (g : Slots Node) (s : State) :=
  g w.acc = s.acc ∧ ∀ i < d, g (w.loc i) = s.mem i

def Unused (w : Wiring S d) (j : Nat) :=
  j ≠ w.acc ∧ ∀ i < d, j ≠ w.loc i

theorem map_exec (w : Wiring S d) (op : Exec d N s z l f) (initial : Realizes w g s) :
    ∃ v, Moves S N g v l f ∧ Realizes w v z ∧ ∀ i, Unused w i → v i = g i := by
  induction op generalizing g with
  | idle _ => exact ⟨g,.idle _,initial,fun _ _ => rfl⟩
  | @leaf s x hx =>
    refine ⟨_,.leaf _ w.bound hx,⟨at_write ..,?_⟩,fun _ h => away h.1⟩
    intro i hi
    exact (away (w.sep i hi)).trans (initial.2 i hi)
  | @load s i hi =>
    refine ⟨_,.copy _ (w.fits i hi) w.bound,⟨(at_write ..).trans (initial.2 i hi),?_⟩,
      fun _ h => away h.1⟩
    intro j hj
    exact (away (w.sep j hj)).trans (initial.2 j hj)
  | @store s i hi =>
    refine ⟨_,.copy _ w.bound (w.fits i hi),⟨(away (w.sep i hi).symm).trans initial.1,?_⟩,
      fun _ h => away (h.2 i hi)⟩
    intro j hj
    by_cases hit : j=i
    · subst j; rw [at_write,saved,initial.1]
    · have ne : w.loc j ≠ w.loc i := fun e => hit (w.inj j hj i hi e)
      rw [away ne,other _ hit,initial.2 j hj]
  | @merge s i a j hi left right =>
    refine ⟨_,.combine (w.fits i hi) w.bound ((initial.2 i hi).trans left)
      (initial.1.trans right),⟨at_write ..,?_⟩,fun _ h => away h.1⟩
    intro t ht
    exact (away (w.sep t ht)).trans (initial.2 t ht)
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨v,e,a,f₁⟩ := ih₁ initial
    obtain ⟨u,h,b,f₂⟩ := ih₂ a
    exact ⟨_,e.seq h,b,fun i off => (f₂ i off).trans (f₁ i off)⟩

def linear {d S : Nat} (lt : d < S) : Wiring S d :=
  ⟨d,id,lt,fun _ i => Nat.lt_trans i lt,fun _ i => Nat.ne_of_lt i,
    fun _ _ _ _ e => e⟩

theorem linear_exec (h : d < S) (op : Exec d N s z l f) :
    Moves S N (pack d s) (pack d z) l f := by
  have init : Realizes (linear h) (pack d s) s :=
    ⟨saved _ _,fun _ hi => other _ (Nat.ne_of_lt hi)⟩
  obtain ⟨v,e,fin,fr⟩ := map_exec _ op init
  have eq : v = pack d z := by
    funext i
    rcases Nat.lt_trichotomy i d with lt|rfl|gt
    · exact (fin.2 _ lt).trans (other z (Nat.ne_of_lt lt)).symm
    · exact fin.1.trans (saved _ _).symm
    · have off : Unused (linear h) i := ⟨Nat.ne_of_gt gt,
        fun _ q => Nat.ne_of_gt (Nat.lt_trans q gt)⟩
      rw [fr _ off,pack,pack,other _ (Nat.ne_of_gt gt),other _ (Nat.ne_of_gt gt),
        op.frame _ (by omega)]
  rwa [eq] at e

theorem map_strict (cap : H ≤ S) (op : Strict H g u l f) :
    Moves S (2^H) g u l f := by
  induction op with
  | idle => exact .idle _
  | phase lt e => exact linear_exec (Nat.lt_of_lt_of_le lt cap) e
  | seq _ _ a b => exact a.seq b

theorem outside (op : Strict H g u l f) : ∀ i, H ≤ i → u i = g i := by
  induction op with
  | idle => exact fun _ _ => rfl
  | @phase d s z l f lt e =>
    intro i hi
    rw [pack,pack,other _ (by omega),other _ (by omega),e.frame _ (by omega)]
  | seq _ _ a b => exact fun i h => (b i h).trans (a i h)

end Paths.ArrayCode

/-! ## Install -/

/-! Normal updates use only the path cells for computation. Any
remaining right siblings are installed by single writes from the bank. -/
namespace Paths.ArrayCode
open Machine Space RealTime

def Stock (H m : Nat) (g c : Slots Node) := ∀ i < m, g (H+i) = c i

def Ready (H m x : Nat) (g c : Slots Node) := Shows g H x ∧ Stock H m g c

variable {H m x t k l f : Nat} {g z c : Slots Node}

theorem protect (run : Strict H g z l f) (old : Stock H m g c) : Stock H m z c :=
  fun i hi => (outside run (H+i) (Nat.le_add_right _ _)).trans (old _ hi)

theorem install (gt : t ≤ H) (src : ∀ j, k ≤ j → j < t →
    ∃ i < m, c i = authentic x j) (aux : Stock H m g c) :
    ∃ z, Moves (H+m) (2^H) g z 0 0 ∧ Stock H m z c ∧
      ∀ j, z j = if k ≤ j ∧ j < t then authentic x j else g j := by
  induction t with
  | zero =>
    exact ⟨g,.idle _,aux,fun j => by simp⟩
  | succ t ih =>
    obtain ⟨v,e,q,r⟩ := ih (by omega) (fun j lo hi => src j lo (by omega))
    by_cases low : k ≤ t
    · obtain ⟨i,hi,eq⟩ := src t low (by omega)
      have cp : Moves (H+m) (2^H) v (write v t (v (H+i))) 0 0 := .copy _ (by omega) (by omega)
      refine ⟨_,e.seq cp,?_,?_⟩
      · exact fun j hj => (away (by omega : H+j ≠ t)).trans (q j hj)
      · intro j
        by_cases same : j=t
        · subst j; rw [at_write,q _ hi,eq,ite_eq_left (by omega)]
        · rw [away same,r j]
          have a : j < t ↔ j < t+1 := by omega
          simp only [a]
    · refine ⟨_,e,q,?_⟩
      intro j
      rw [r j,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem ordinary (inside : x+1 < 2^(k+m+1)) (old : Ready (k+m+1) m x g c)
    (due : ∀ j, k ≤ j → 2^(j+1) ∣ x+1 → ∃ i < m, c i = authentic (x+1) j) :
    ∃ z l f, Moves (k+m+1+m) (2^(k+m+1)) g z l f ∧
      l ≤ 2^k ∧ f ≤ 2^k-1+m ∧ Ready (k+m+1) m (x+1) z c := by
  obtain ⟨t,ht,w,no⟩ := last_change (by omega) inside
  obtain ⟨u,e,r⟩ := partial_strict inside old.1 ht w no (Nat.min_le_right k t)
  have src : ∀ j, k ≤ j → j < t → ∃ i < m, c i = authentic (x+1) j := by
    intro j lo lt
    exact due j lo (Nat.dvd_trans (Nat.pow_dvd_pow 2 lt) w)
  obtain ⟨z,h,a,q⟩ := install (by omega : t ≤ k+m+1) src (protect e old.2)
  have pow := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.min_le_left k t)
  have gap := pow_gap (min k t)
  refine ⟨z,_,_,(map_strict (Nat.le_add_right (k+m+1) m) e).seq h,pow,by omega,?_,a⟩
  intro j hj
  rw [q]
  split
  · rfl
  · exact r j hj (by omega)

/-- The array capacity is H+m. Initialization starts with arbitrary
contents. All entries, including inactive bank cells, are specified. -/
structure Device (H m T U : Nat) where
  stock : Nat → Slots Node
  boot : ∀ g, ∃ z l f, Moves (H+m) (2^H) g z l f ∧ Ready H m 0 z (stock 0)
  step : ∀ x g, x+1 < 2^H → Ready H m x g (stock x) →
    ∃ z l f, Moves (H+m) (2^H) g z l f ∧ l ≤ T ∧ f ≤ U ∧ Ready H m (x+1) z (stock (x+1))

theorem init_path (supp : Stock H m g c) :
    ∃ z l f, Moves (H+m) (2^H) g z l f ∧ Ready H m 0 z c := by
  obtain ⟨v,e,vw,_⟩ := strict_rebuild g (Nat.two_pow_pos H) (Nat.le_refl H)
  exact ⟨v,_,_,map_strict (Nat.le_add_right _ _) e,vw,protect e supp⟩

def sentinel (k : Nat) : Slots Node := fun _ => ⟨2^(k+1)+2^k,k⟩

theorem fixed_stock (sm : m ≤ 1) (k : Nat) (g : Slots Node) :
    ∃ z l f, Moves (k+m+1+m) (2^(k+m+1)) g z l f ∧ Stock (k+m+1) m z (sentinel k) := by
  by_cases one : m=1
  · let H := k+m+1
    have lim : 2^(k+1)+2^k+2^k ≤ 2^H := by
      unfold H; rw [one,Nat.add_assoc,←Nat.two_pow_succ,←Nat.two_pow_succ]
      exact Nat.le_refl _
    obtain ⟨v,e,r,_⟩ := root (aliasAt g k) (Nat.le_refl k) lim
    have run := linear_exec (by unfold H; omega : k < H+m) e
    rw [pack_alias] at run
    have cp : Moves (H+m) (2^H) (pack k v) (write (pack k v) H (pack k v k)) 0 0 :=
      .copy _ (by unfold H; omega) (by omega)
    refine ⟨_,_,_,run.seq cp,?_⟩
    intro i hi
    have d : i=0 := by omega
    change write _ H _ (H+i) = _
    rw [d,Nat.add_zero,at_write,pack,saved,r]
    rfl
  · exact ⟨g,_,_,.idle _,fun _ hi => False.elim (by omega)⟩

def tiny (k m : Nat) (sm : m ≤ 1) : Device (k+m+1) m (2^k) (2^k-1+m) where
  stock := fun _ => sentinel k
  boot g := by
    obtain ⟨u,_,_,a,aux⟩ := fixed_stock sm k g
    obtain ⟨z,_,_,e,r⟩ := init_path aux
    exact ⟨z,_,_,a.seq e,r⟩
  step x g inside old := by
    apply ordinary inside old
    intro j lo div
    obtain ⟨one,ej,en⟩ := one_future sm inside lo div
    refine ⟨0,by omega,?_⟩
    unfold authentic
    rw [sib_right div,ej,en]
    rfl

end Paths.ArrayCode

/-! ## SlotService -/

/-! The service round uses the b low cells, all m bank cells, and
path cell b as the destination for leaves and merges. -/
namespace Paths.ArrayCode
open Machine Space RealTime

variable {b m x : Nat} {g : Slots Node}

def service (b m : Nat) : Wiring (height b m+m) (b+m) where
  acc := b
  loc i := if i < b then i else height b m+(i-b)
  bound := by unfold height; omega
  fits := by intro i hi; unfold height; split <;> omega
  sep := by intro i hi; unfold height; split <;> omega
  inj := by intro i hi j hj e; unfold height at e; split at e <;> split at e <;> omega

theorem service_bank (b m j : Nat) :
    (service b m).loc (b+j) = height b m+j := by simp [service,Nat.not_lt_of_le (Nat.le_add_right b j)]

theorem service_free {j : Nat} (lt : b < j) (hi : j < height b m) :
    Unused (service b m) j := by
  refine ⟨Nat.ne_of_gt lt,?_⟩
  intro i _
  simp only [service]
  split <;> omega

def tightMerges (b m : Nat) := 2^(b+1)-1+m+(2^b-1-(b+1))

theorem service_step (inside : x+1 < 2^(height b m)) (hm : 0 < m)
    (non : ¬ 2^(b+1) ∣ x+1) (adv : elapsed b m (x+1) = elapsed b m x + 1)
    (old : Ready (height b m) m x g (bank b m x)) :
    ∃ z l f, Moves (height b m+m) (2^(height b m)) g z l f ∧
      l = 2^(b+1)+2^b-1 ∧ f ≤ tightMerges b m ∧ Ready (height b m) m (x+1) z (bank b m (x+1)) := by
  let H := height b m
  let s : State := ⟨fun i => g ((service b m).loc i),g b⟩
  have wired : Realizes (service b m) g s := ⟨rfl,fun _ _ => rfl⟩
  have mx : Matches s b m (bank b m x) := by
    intro j hj
    change g ((service b m).loc (b+j)) = _
    rw [service_bank]
    exact old.2 j hj
  obtain ⟨z,f,e,cf,stored,_⟩ := tick_at (Nat.le_refl b) hm adv mx
  obtain ⟨u,tick,w,fr⟩ := map_exec (service b m) e wired
  have bank' : Stock H m u (bank b m (x+1)) := by
    intro j hj
    have h := w.2 (b+j) (by omega)
    rw [service_bank] at h
    exact h.trans (stored j hj)
  obtain ⟨v,re,low,same⟩ := strict_rebuild u inside (by unfold height; omega : b+1 ≤ height b m)
  have gap := pow_gap (b+1)
  have pos := Nat.two_pow_pos b
  refine ⟨v,_,_,tick.seq (map_strict (Nat.le_add_right _ m) re),by omega,
    by unfold tightMerges; omega,?_,protect re bank'⟩
  intro j hj
  by_cases lt : j < b+1
  · exact low j lt
  · have div : ¬2^j ∣ x+1 := fun d => non (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : b+1 ≤ j)) d)
    rw [same _ (by omega),fr _ (service_free (by omega) hj),old.1 _ hj,stable div]

theorem cold_bank (b m : Nat) (g : Slots Node) (n : Nat) (le : n ≤ m) :
    ∃ u, Moves (height b m+m) (2^(height b m)) g u n 0 ∧ Stock (height b m) n u initial := by
  induction n with
  | zero => exact ⟨g,.idle _,fun _ hi => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨u,e,a⟩ := ih (by omega)
    have next := Moves.leaf (N:=2^(height b m)) u
      (by omega : height b m+n < height b m+m) (Nat.two_pow_pos _)
    refine ⟨_,e.seq next,?_⟩
    intro i hi
    by_cases eq : i=n
    · subst i; rw [at_write]; rfl
    · exact (away (by omega : height b m+i ≠ height b m+n)).trans (a i (by omega))

def packed (b m : Nat) (small : m < 2^(b+1)) :
    Device (height b m) m (2^(b+1)+2^b-1) (tightMerges b m) where
  stock := bank b m
  boot g := by
    obtain ⟨u,e,h⟩ := cold_bank b m g m (Nat.le_refl _)
    have eq : bank b m 0 = initial := by
      unfold bank; rw [show elapsed b m 0 = 0 by simp [elapsed],Bank.run]
    rw [eq]
    obtain ⟨v,_,_,run,view⟩ := init_path h
    exact ⟨v,_,_,e.seq run,view⟩
  step x g inside old := by
    rcases elapsed_step small x with same|⟨hm,non,adv⟩
    · have eq : bank b m (x+1) = bank b m x := by unfold bank; rw [same]
      have due : ∀ j, b+1 ≤ j → 2^(j+1) ∣ x+1 → ∃ i < m, bank b m x i = authentic (x+1) j := by
        intro j hj div
        obtain ⟨i,hi,v⟩ := ready_right inside (by omega) hj div
        rw [eq] at v
        exact ⟨_,hi,by unfold authentic; rw [sib_right div]; exact v⟩
      obtain ⟨z,l,f,op,cl,cf,r⟩ := ordinary inside old due
      rw [eq]
      have pos := Nat.two_pow_pos b
      exact ⟨z,l,f,op,by omega,Nat.le_trans cf (Nat.le_add_right _ _),r⟩
    · obtain ⟨z,l,f,op,cl,cf,r⟩ := service_step inside hm non adv old
      exact ⟨z,l,f,op,by omega,cf,r⟩

end Paths.ArrayCode

/-! ## SlotFull -/

/-! A flat array can also implement the one-extra-cell construction.
At the end of each call the last cell receives a copy of path cell zero.
It supplies no additional value across calls. -/
namespace Paths.ArrayCode
open Machine Space RealTime

variable {H m b x S p T U : Nat} {g : Slots Node} {s : State}

def extended (b m x : Nat) : Slots Node :=
  fun i => if i<m then bank b m x i else authentic x 0

theorem duplicate (ok : Invariant b m x s) :
    ∃ z, Moves (height b m+(m+1)) (2^(height b m)) (pack (height b m+m) s) z 0 0 ∧
      Ready (height b m) (m+1) x z (extended b m x) := by
  let H := height b m
  have pos : 0 < H := by unfold H height; omega
  refine ⟨_,.copy _ (i:=0) (d:=height b m+m) (by omega) (by omega),?_,?_⟩
  · intro j hj
    rw [away (by omega),pack,other _ (by omega)]
    exact ok.1 j hj
  · intro i hi
    unfold extended
    by_cases lt : i<m
    · rw [ite_eq_left lt,away (by omega),pack,other _ (by omega)]
      exact ok.2 i lt
    · rw [ite_eq_right lt,show i=m by omega,at_write,pack,other _ (by omega)]
      exact ok.1 0 pos

def spare (b m : Nat) (small : m < 2^(b+1)) :
    Device (height b m) (m+1) (2^(b+1)) (2^(b+1)-1+m) where
  stock := extended b m
  boot g := by
    let d := height b m+m
    obtain ⟨z,e,inv⟩ := setup b m (aliasAt g d)
    have run := linear_exec (Nat.lt_succ_self d) e
    rw [pack_alias] at run
    obtain ⟨v,h,r⟩ := duplicate inv
    exact ⟨v,_,_,run.seq h,r⟩
  step x g inside old := by
    let d := height b m+m
    have inv : Invariant b m x (aliasAt g d) := by
      refine ⟨old.1,?_⟩
      intro j hj
      change g (height b m+j) = _
      rw [old.2 j (by omega),extended,ite_eq_left hj]
    obtain ⟨u,l,f,e,cl,cf,new⟩ := peak_step small inside inv
    have run := linear_exec (Nat.lt_succ_self d) e
    rw [pack_alias] at run
    obtain ⟨v,h,r⟩ := duplicate new
    exact ⟨v,_,_,run.seq h,cl,cf,r⟩

def layout (H x : Nat) (c : Slots Node) : Slots Node :=
  fun j => if j<H then authentic x j else c (j-H)

theorem layout_ready (H m x : Nat) (c : Slots Node) : Ready H m x (layout H x c) c := by
  constructor
  · intro j hj; simp [layout,hj,authentic]
  · intro i _; simp [layout,Nat.not_lt_of_le (Nat.le_add_right H i)]

theorem rows {v : Node} {c : Slots Node} (ok : Ready H m x g c) :
    v ∈ cells g 0 (H+m) ↔ v ∈ image H x (cells c 0 m) := by
  rw [at_zero,mem_image,at_zero]
  constructor
  · rintro ⟨j,hj,rfl⟩
    by_cases lt : j<H
    · left; rw [ok.1 j lt]; exact ⟨lt,rfl⟩
    · right; exact ⟨j-H,by omega,by rw [←ok.2 _ (by omega),Nat.add_sub_of_le (by omega)]⟩
  · rintro (⟨lt,eq⟩|⟨i,hi,rfl⟩)
    · exact ⟨v.ht,by omega,by rw [ok.1 _ lt,←eq]⟩
    · exact ⟨H+i,by omega,(ok.2 _ hi).symm⟩

theorem to_route (dev : Device H m T U) (sp : H+m ≤ p) :
    Nonempty (Route H m p T) := by
  refine ⟨⟨fun x => cells (dev.stock x) 0 m,fun _ _ => by simp,?_⟩⟩
  intro x inside
  have init := layout_ready H m x (dev.stock x)
  obtain ⟨z,l,f,op,cl,_,new⟩ := dev.step x _ inside init
  obtain ⟨y,w,cost⟩ := moves_walk op sp
  exact ⟨y,via_walk w (by rwa [cells_len]) (by rwa [image_len,cells_len])
    (fun _ => (rows init).mp) (fun _ => (rows new).mpr),cost ▸ cl⟩

end Paths.ArrayCode

/-! ## TightMachine -/

/-! Equivalence of the peak feasibility test in the relaxation and
feasibility by single-cell instructions with a finite merge cap. -/
namespace Paths.ArrayCode
open RealTime

variable {H m b p T U T' U' : Nat}

def Device.relax (dev : Device H m T U) (time : T ≤ T') (bill : U ≤ U') : Device H m T' U' where
  stock := dev.stock
  boot := dev.boot
  step x g inside h := by
    obtain ⟨v,l,f,e,cl,cf,r⟩ := dev.step x g inside h
    exact ⟨v,l,f,e,Nat.le_trans cl time,Nat.le_trans cf bill,r⟩

def Feasible (H p T U : Nat) := ∃ r, H+r ≤ p ∧ Nonempty (Device H r T U)

theorem relax_peak (ok : Feasible H p T U) : Space.Fits H p T := by
  obtain ⟨r,sp,⟨a⟩⟩ := ok
  exact ⟨r,sp,to_route a sp⟩

def mergeCap (b m : Nat) :=
  if m ≤ 1 then 2^(b+1)-1+m else tightMerges b m

theorem realization (small : m < 2^(b+1))
    (low : 2^(b+1) ≤ T) (high : T < 2^(b+1+1)) (p : Nat) :
    Feasible (height b m) p T (mergeCap b m) ↔ Space.Fits (height b m) p T := by
  refine ⟨relax_peak,?_⟩
  intro possible
  obtain ⟨sp,rest⟩ := (Space.peak_curve small low high p).mp possible
  by_cases sm : m ≤ 1
  · exact ⟨m,sp,⟨(tiny (b+1) m sm).relax low (by simp [mergeCap,sm])⟩⟩
  · rw [mergeCap,ite_eq_right sm]
    rcases rest with impossible|room|enough
    · contradiction
    · exact ⟨m+1,room,⟨(spare b m small).relax low (Nat.le_add_right _ _)⟩⟩
    · exact ⟨m,sp,⟨(packed b m small).relax enough (Nat.le_refl _)⟩⟩

theorem exact_spare (small : m < 2^(b+1)) (p : Nat) :
    Feasible (height b m) p (2^(b+1)) (2^(b+1)-1+m) ↔ Space.minPeak (height b m) m ≤ p := by
  have hi : 2^(b+1) < 2^(b+1+1) := by rw [Nat.two_pow_succ (b+1)]; have := Nat.two_pow_pos (b+1); omega
  unfold Space.minPeak
  constructor
  · intro possible
    obtain ⟨sp,rest⟩ := (Space.peak_curve small (Nat.le_refl _) hi p).mp (relax_peak possible)
    split
    · omega
    · rename_i big
      have bp := Space.positive_base small (by omega)
      have := Nat.one_lt_two_pow (Nat.ne_of_gt bp)
      omega
  · intro space
    split at space
    · rename_i sm
      exact ⟨m,space,⟨tiny (b+1) m sm⟩⟩
    · exact ⟨m+1,space,⟨spare b m small⟩⟩

theorem optimum (small : m < 2^(b+1)) (big : 2 ≤ m)
    (bill : tightMerges b m ≤ U) (T : Nat) :
    Feasible (height b m) (height b m+m) T U ↔ 2^(b+1)+2^b-1 ≤ T := by
  constructor
  · exact fun ok => (Space.tight_time small big T).mp (relax_peak ok)
  · exact fun time => ⟨m,Nat.le_refl _,⟨(packed b m small).relax time bill⟩⟩

theorem physical20 (T : Nat) : Feasible 20 35 T 33 ↔ 23 ≤ T :=
  optimum (b:=3) (m:=15) (by decide) (by decide) (by decide) T

theorem extra20 (p : Nat) : Feasible 20 p 16 30 ↔ 36 ≤ p :=
  exact_spare (b:=3) (m:=15) (by decide) p

end Paths.ArrayCode

/-! ## Unified -/

/-! End-to-end interpretation. Fix a finite trace for setup and a trace
for each public time, before choosing the label type and the functions.
An uncharged prefix of setup initializes the array from arbitrary data.
No register contents above capacity can affect a path. -/
namespace Paths.ArrayCode
open Machine Space

variable {H m x T U i S N : Nat} {α : Type} {g z : Slots α} {code : List Command}

def Agree (S : Nat) (g z : Slots α) := ∀ j < S, g j = z j

theorem runs_agree (safe : ∀ op ∈ code, legal S N op) (L : Labels α) (h : Agree S g z) :
    Agree S (code.foldl (execute L) g) (code.foldl (execute L) z) := by
  induction code generalizing g z with
  | nil => exact h
  | cons op more ih =>
    simp only [List.foldl_cons]
    apply ih (fun _ mem => safe _ (List.mem_cons_of_mem _ mem))
    have ok := safe op (by simp)
    intro i hi
    cases op with
    | leaf d a =>
      by_cases e : i=d <;> simp [execute,write,e,h i hi]
    | copy j d =>
      by_cases e : i=d <;> simp [execute,write,e,h i hi,h j ok.1]
    | combine j d a t =>
      by_cases e : i=d <;> simp [execute,write,e,h i hi,h j ok.1,h d ok.2]

def clearCode (n : Nat) : List Command :=
  (List.range n).map (fun i => Command.leaf i 0)

theorem clear_legal (S H : Nat) : ∀ op ∈ clearCode S, legal S (2^H) op := by
  intro op mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact ⟨List.mem_range.mp hi,Nat.two_pow_pos _⟩

theorem cleared (L : Labels α) (g : Slots α) (S : Nat) :
    Agree S ((clearCode S).foldl (execute L) g) (erase L RealTime.initial) := by
  induction S with
  | zero => exact fun _ h => False.elim (by omega)
  | succ S ih =>
    have e : clearCode (S+1) = clearCode S ++ [.leaf S 0] := by
      simp [clearCode,List.range_succ]
    rw [e,List.foldl_append]
    intro j hj
    simp only [List.foldl_cons,List.foldl_nil,execute]
    by_cases hit : j=S
    · subst j; rw [at_write]; rfl
    · exact (away hit).trans (ih j (by omega))

theorem canonical {c u : Slots Node} (ok : Ready H m x u c) (L : Labels α) :
    Agree (H+m) (erase L u) (erase L (layout H x c)) := by
  intro j hj
  unfold erase
  apply congrArg (label L)
  by_cases lo : j < H
  · rw [ok.1 j lo,layout,ite_eq_left lo]; rfl
  · rw [layout,ite_eq_right lo,←ok.2 (j-H) (by omega),Nat.add_sub_of_le (by omega)]

theorem compose {a b c : Slots α} (h : Agree S a b) (r : Agree S b c) :
    Agree S a c := fun j hj => (h j hj).trans (r j hj)

structure Program where
  start : List Command
  step : Nat → List Command

def memory (P : Program) (L : Labels α) (g : Slots α) : Nat → Slots α
  | 0 => P.start.foldl (execute L) g
  | x+1 => (P.step x).foldl (execute L) (memory P L g x)

def Correct (H S T U : Nat) (P : Program) :=
  (∀ op ∈ P.start, legal S (2^H) op) ∧
  (∀ x, x+1 < 2^H → (∀ op ∈ P.step x, legal S (2^H) op) ∧
    ((P.step x).map leaves).sum ≤ T ∧ ((P.step x).map merges).sum ≤ U) ∧
  ∀ (α : Type) (L : Labels α) (g : Slots α) (x : Nat), x < 2^H →
    ∀ j < H, memory P L g x j = L.val (sib x j) j

theorem compile (D : Device H m T U) : ∃ P, Correct H (H+m) T U P := by
  let state := fun x => layout H x (D.stock x)
  obtain ⟨a,_,_,boot,r⟩ := D.boot RealTime.initial
  obtain ⟨pre,safe,_,_,init⟩ := commands boot
  have step : ∀ x, ∃ code : List Command, x+1 < 2^H →
      (∀ op ∈ code, legal (H+m) (2^H) op) ∧
      (code.map leaves).sum ≤ T ∧ (code.map merges).sum ≤ U ∧
      ∀ (α : Type) (L : Labels α),
        Agree (H+m) (code.foldl (execute L) (erase L (state x))) (erase L (state (x+1))) := by
    intro x
    by_cases inside : x+1 < 2^H
    · obtain ⟨z,l,f,e,cl,cf,ready⟩ := D.step x _ inside (layout_ready H m x (D.stock x))
      obtain ⟨code,sc,el,ef,act⟩ := commands e
      refine ⟨code,fun _ => ⟨sc,by rwa [el],by rwa [ef],?_⟩⟩
      intro α L
      unfold state
      rw [act]
      exact canonical ready L
    · exact ⟨[],fun h => False.elim (inside h)⟩
  let P : Program := ⟨clearCode (H+m) ++ pre,fun x => Classical.choose (step x)⟩
  refine ⟨P,?_,?_,?_⟩
  · intro op mem
    rcases List.mem_append.mp mem with h|h
    · exact clear_legal _ _ _ h
    · exact safe _ h
  · intro x inside
    obtain ⟨h,cl,cf,_⟩ := Classical.choose_spec (step x) inside
    exact ⟨h,cl,cf⟩
  · intro α L g x inside
    have all : Agree (H+m) (memory P L g x) (erase L (state x)) := by
      induction x with
      | zero =>
        change Agree (H+m) ((clearCode (H+m) ++ pre).foldl (execute L) g) _
        rw [List.foldl_append]
        apply compose (runs_agree safe L (cleared L g _))
        rw [init]; exact canonical r L
      | succ x ih =>
        obtain ⟨h,_,_,fact⟩ := Classical.choose_spec (step x) inside
        exact compose (runs_agree h L (ih (by omega))) (fact α L)
    intro j hj
    rw [all j (by omega)]
    simp [state,erase,layout,hj,authentic,label]

end Paths.ArrayCode

/-! ## Guard -/

/-! The converse exploits the universal quantifier in Correct.
Use node addresses as values. A merge with incorrect inputs retains
the old right value. Its instruction can be simulated by doing nothing. -/
namespace Paths.ArrayCode
open Machine RealTime

def guarded : Labels Node where
  val a j := ⟨a,j⟩
  merge a j x y := if x=⟨a,j⟩ ∧ y=⟨a+2^j,j⟩ then ⟨a,j+1⟩ else y
  law := by intro a j; simp

variable {S H m N T U : Nat} {g : Slots Node} {code : List Command}

theorem interpret_one {op : Command} (ok : legal S N op) (g : Slots Node) :
    ∃ f, Moves S N g (execute guarded g op) (leaves op) f ∧ f ≤ merges op := by
  cases op with
  | leaf d a => exact ⟨0,.leaf _ ok.1 ok.2,Nat.le_refl _⟩
  | copy i d => exact ⟨0,.copy _ ok.1 ok.2,Nat.le_refl _⟩
  | combine i d a j =>
    by_cases pair : g i = ⟨a,j⟩ ∧ g d = ⟨a+2^j,j⟩
    · simp only [execute,guarded,ite_eq_left pair]
      exact ⟨1,.combine ok.1 ok.2 pair.1 pair.2,Nat.le_refl _⟩
    · have same : write g d (g d) = g := by
        funext t
        by_cases eq : t=d <;> simp [write,eq]
      simp only [execute,guarded,ite_eq_right pair,same]
      exact ⟨0,.idle _,Nat.zero_le _⟩

theorem interpret (ok : ∀ op ∈ code, legal S N op) (g : Slots Node) :
    ∃ f, Moves S N g (code.foldl (execute guarded) g) (code.map leaves).sum f ∧
      f ≤ (code.map merges).sum := by
  induction code generalizing g with
  | nil => exact ⟨0,.idle _,by simp⟩
  | cons op more ih =>
    obtain ⟨f,h,c⟩ := interpret_one (ok op (by simp)) g
    obtain ⟨n,e,k⟩ := ih (fun _ mem => ok _ (List.mem_cons_of_mem _ mem)) (execute guarded g op)
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    exact ⟨_,h.seq e,Nat.add_le_add c k⟩

def history (P : Program) (x : Nat) := memory P guarded initial x

def savedAt (P : Program) (H x : Nat) : Slots Node := fun i => history P x (H+i)

theorem move_ready {P : Program} {x : Nat} (ok : Correct H (H+m) T U P)
    (inside : x < 2^H) (h : Agree (H+m) g (history P x)) :
    Ready H m x g (savedAt P H x) := by
  refine ⟨?_,fun i hi => h (H+i) (by omega)⟩
  intro j hj
  exact (h j (by omega)).trans (ok.2.2 _ guarded initial x inside j hj)

theorem ready_agree {P : Program} {x : Nat} (ok : Correct H (H+m) T U P)
    (inside : x < 2^H) (old : Ready H m x g (savedAt P H x)) :
    Agree (H+m) g (history P x) := by
  intro j hj
  by_cases lo : j<H
  · exact (old.1 _ lo).trans (ok.2.2 _ guarded initial x inside j lo).symm
  · have same := old.2 (j-H) (by omega)
    unfold savedAt at same
    rwa [Nat.add_sub_of_le (by omega : H ≤ j)] at same

def reflect {P : Program} (ok : Correct H (H+m) T U P) : Device H m T U where
  stock := savedAt P H
  boot g := by
    obtain ⟨_,e,_⟩ := interpret (clear_legal (H+m) H) g
    obtain ⟨_,a,_⟩ := interpret ok.1 ((clearCode (H+m)).foldl (execute guarded) g)
    have c : Agree (H+m) ((clearCode (H+m)).foldl (execute guarded) g) initial := cleared guarded g _
    exact ⟨_,_,_,e.seq a,move_ready ok (Nat.two_pow_pos H) (runs_agree ok.1 guarded c)⟩
  step x g inside old := by
    obtain ⟨safe,l,f⟩ := ok.2.1 _ inside
    have h := ready_agree ok (by omega : x < 2^H) old
    obtain ⟨_,e,c⟩ := interpret safe g
    exact ⟨_,_,_,e,l,Nat.le_trans c f,move_ready ok inside (runs_agree safe guarded h)⟩

theorem equivalence (H m T U : Nat) :
    (∃ P, Correct H (H+m) T U P) ↔ Nonempty (Device H m T U) :=
  ⟨fun ⟨_,ok⟩ => ⟨reflect ok⟩,fun ⟨D⟩ => compile D⟩

end Paths.ArrayCode

/-! ## SemanticPeak -/

/-! Peak storage as an exact statement about value programs, with no
symbolic correctness precondition. -/
namespace Paths.ArrayCode
open RealTime

variable {S N H p b m T U : Nat} {P : Program}

theorem untouched {g z : Slots Node} {l f : Nat} (run : Moves S N g z l f) :
    ∀ j, S ≤ j → z j = g j := by
  induction run with
  | idle => exact fun _ _ => rfl
  | leaf _ hd _ => exact fun _ _ => away (by omega)
  | copy _ _ hd => exact fun _ _ => away (by omega)
  | combine _ hd _ _ => exact fun _ _ => away (by omega)
  | seq _ _ a b => exact fun j hj => (b j hj).trans (a j hj)

theorem path_fits (ok : Correct H p T U P) : H ≤ p := by
  by_cases big : p < H
  · obtain ⟨_,e,_⟩ := interpret ok.1 initial
    have start := untouched e p (Nat.le_refl p)
    have visible := ok.2.2 _ guarded initial 0 (Nat.two_pow_pos H) p big
    change (P.start.foldl (execute guarded) initial) p = ⟨sib 0 p,p⟩ at visible
    rw [start,sib_right (Nat.dvd_zero _)] at visible
    have := Nat.two_pow_pos p
    simp only [initial,Node.mk.injEq] at visible
    omega
  · omega

theorem raise_space (ok : Correct H S T U P) (le : S ≤ p) : Correct H p T U P := by
  have liftOp : ∀ op, legal S (2^H) op → legal p (2^H) op := by
    intro op h
    cases op <;> simp only [legal] at * <;> omega
  refine ⟨fun _ mem => liftOp _ (ok.1 _ mem),?_,ok.2.2⟩
  intro x inside
  obtain ⟨h,c⟩ := ok.2.1 x inside
  exact ⟨fun _ mem => liftOp _ (h _ mem),c⟩

theorem semantic (H p T U : Nat) :
    (∃ P, Correct H p T U P) ↔ Feasible H p T U := by
  constructor
  · rintro ⟨P,h⟩
    have le := path_fits h
    refine ⟨p-H,by omega,?_⟩
    apply (equivalence _ _ _ _).mp
    rw [Nat.add_sub_of_le le]
    exact ⟨_,h⟩
  · rintro ⟨r,sp,⟨dev⟩⟩
    obtain ⟨P,h⟩ := compile dev
    exact ⟨P,raise_space h sp⟩

theorem curve (small : m < 2^(b+1))
    (low : 2^(b+1) ≤ T) (high : T < 2^(b+1+1)) (p : Nat) :
    (∃ P, Correct (height b m) p T (mergeCap b m) P) ↔
      height b m+m ≤ p ∧
        (m ≤ 1 ∨ height b m+m+1 ≤ p ∨ 2^(b+1)+2^b-1 ≤ T) :=
  (semantic _ _ _ _).trans ((realization small low high p).trans (Space.peak_curve small low high p))

theorem free_merges (small : m < 2^(b+1))
    (low : 2^(b+1) ≤ T) (high : T < 2^(b+1+1)) (p : Nat) :
    (∃ U P, Correct (height b m) p T U P) ↔
      height b m+m ≤ p ∧
        (m ≤ 1 ∨ height b m+m+1 ≤ p ∨ 2^(b+1)+2^b-1 ≤ T) := by
  constructor
  · rintro ⟨U,P,ok⟩
    exact (Space.peak_curve small low high p).mp
      (relax_peak ((semantic _ _ _ _).mp ⟨P,ok⟩))
  · exact fun h => ⟨_,(curve small low high p).mpr h⟩

theorem semantic_time (small : m < 2^(b+1)) (big : 2 ≤ m) (T : Nat) :
    (∃ U P, Correct (height b m) (height b m+m) T U P) ↔ 2^(b+1)+2^b-1 ≤ T := by
  constructor
  · rintro ⟨U,P,ok⟩
    exact (Space.tight_time small big T).mp (relax_peak ((semantic _ _ _ _).mp ⟨P,ok⟩))
  · exact fun t => ⟨_,(semantic _ _ _ _).mpr
      ((optimum small big (Nat.le_refl _) _).mpr t)⟩

theorem hard20 (T : Nat) : (∃ P, Correct 20 35 T 33 P) ↔ 23 ≤ T :=
  (semantic _ _ _ _).trans (physical20 T)

theorem fast20 (p : Nat) : (∃ P, Correct 20 p 16 30 P) ↔ 36 ≤ p :=
  (semantic _ _ _ _).trans (extra20 p)

theorem unlimited20 (T : Nat) : (∃ U P, Correct 20 35 T U P) ↔ 23 ≤ T :=
  semantic_time (b:=3) (m:=15) (by decide) (by decide) T

end Paths.ArrayCode

/-! ## Pointwise -/

namespace Paths.ArrayCode
open Machine Space RealTime

variable {S N H x t l f T U : Nat} {P : Program} {g z : Slots Node}

/-- Simulate a fixed-address trace in the accumulator machine to
recover the simultaneous leaf and split-position accounting. -/
theorem with_acc (op : Moves S N g z l f) (a : Node) :
    ∃ v, Exec S N ⟨g,a⟩ ⟨z,v⟩ l f := by
  induction op generalizing a with
  | idle => exact ⟨a,.idle _⟩
  | @leaf g d x hd hx =>
    have e : Exec S N ⟨g,a⟩ ⟨g,⟨x,0⟩⟩ 1 0 := .leaf _ hx
    exact ⟨_,e.seq (.store _ hd)⟩
  | @copy g i d hi hd =>
    have e : Exec S N ⟨g,a⟩ ⟨g,g i⟩ 0 0 := .load _ hi
    exact ⟨_,e.seq (.store _ hd)⟩
  | @combine g i d u j hi hd left right =>
    have e : Exec S N ⟨g,a⟩ ⟨g,g d⟩ 0 0 := .load _ hd
    have w : Exec S N ⟨g,g d⟩ ⟨g,⟨u,j+1⟩⟩ 0 1 := .merge hi left right
    exact ⟨_,(e.seq w).seq (.store _ hd)⟩
  | seq _ _ a₁ a₂ =>
    obtain ⟨b,k⟩ := a₁ a
    obtain ⟨c,h⟩ := a₂ b
    exact ⟨c,k.seq h⟩

theorem pointwise_lower (ok : Correct H H T U P) (inside : x+1 < 2^H) (ht : t < H)
    (w : 2^t ∣ x+1) (no : ¬2^(t+1) ∣ x+1) :
    2^t ≤ ((P.step x).map leaves).sum ∧ 2^t-1 ≤ ((P.step x).map merges).sum := by
  obtain ⟨f,e,c⟩ := interpret (ok.2.1 x inside).1 (history P x)
  obtain ⟨a,op⟩ := with_acc e (history P x 0)
  obtain ⟨L,F,ll,lf,sim⟩ := ledger op
  have old : ∀ j < H, Paid (path H x) L F (history P x j) := by
    intro j hj
    have prev : history P x j = ⟨sib x j,j⟩ := ok.2.2 _ guarded initial x (by omega) j hj
    rw [prev]; exact .pre ⟨hj,rfl⟩
  have paid := sim (path H x) L F ⟨old,old 0 (by omega)⟩ (fun _ q => q) (fun _ q => q)
  have make : ∀ j < H, Paid (path H x) L F ⟨sib (x+1) j,j⟩ := by
    intro j hj
    have next : history P (x+1) j = ⟨sib (x+1) j,j⟩ := ok.2.2 _ guarded initial _ inside j hj
    rw [←next]
    exact paid.1 _ hj
  have bound := path_bound ht w no make
  omega

end Paths.ArrayCode

/-! ## OptimumAll -/

/-! A single strict program attains both minima on every transition
for every choice of labels, including when the initial data are arbitrary. -/
namespace Paths.ArrayCode
open Machine Space RealTime

variable {H x t T U h : Nat} {P : Program}

def onPath {α : Type} (H x : Nat) (L : Labels α) (g : Slots α) :=
  ∀ j < H, g j = L.val (sib x j) j

theorem strict_start (H : Nat) :
    ∃ pre : List Command, (∀ op ∈ pre, legal H (2^H) op) ∧
      ∀ (α : Type) (L : Labels α) (g : Slots α),
      onPath H 0 L (pre.foldl (execute L) g) := by
  obtain ⟨z,e,v,_⟩ := strict_rebuild initial (Nat.two_pow_pos H) (Nat.le_refl H)
  obtain ⟨s,k,_,_,a⟩ := commands (map_strict (Nat.le_refl H) e)
  refine ⟨clearCode H ++ s,?_,?_⟩
  · intro op mem
    rcases List.mem_append.mp mem with r|r
    · exact clear_legal _ _ _ r
    · exact k _ r
  · intro α L g j hj
    rw [List.foldl_append]
    have eq := runs_agree k L (cleared L g H)
    rw [a] at eq
    rw [eq j hj]
    simp only [erase,v _ hj,label]

theorem strict_one (H x : Nat) : ∃ code : List Command, x+1 < 2^H →
    (∀ op ∈ code, legal H (2^H) op) ∧
    (code.map leaves).sum = weight H (x+1) ∧
    (code.map merges).sum = weight H (x+1)-1 ∧
    ∀ (α : Type) (L : Labels α) (g : Slots α), onPath H x L g →
      onPath H (x+1) L (code.foldl (execute L) g) := by
  by_cases inside : x+1 < 2^H
  · obtain ⟨t,ht,w,no⟩ := last_change (by omega) inside
    obtain ⟨z,e,v⟩ := strict_step inside (g:=authentic x) (fun _ _ => rfl) ht w no
    obtain ⟨code,s,l,f,a⟩ := commands (map_strict (Nat.le_refl H) e)
    have hw := weight_val ht w no
    refine ⟨code,fun _ => ⟨s,l.trans hw.symm,by rw [f,hw],?_⟩⟩
    intro α L g old j hj
    have prev : Agree H g (erase L (authentic x)) := old
    have next := runs_agree s L prev
    rw [a] at next
    rw [next j hj]
    simp only [erase,v _ hj,label]
  · exact ⟨[],fun h => False.elim (inside h)⟩

theorem pointwise_attained (H : Nat) : ∃ P, Correct H H (2^(H-1)) (2^(H-1)-1) P ∧
    ∀ x, x+1 < 2^H → ((P.step x).map leaves).sum = weight H (x+1) ∧
      ((P.step x).map merges).sum = weight H (x+1)-1 := by
  obtain ⟨pre,s,start⟩ := strict_start H
  let P : Program := ⟨pre,fun x => Classical.choose (strict_one H x)⟩
  refine ⟨P,⟨s,?_,?_⟩,?_⟩
  · intro x inside
    obtain ⟨safe,l,f,_⟩ := Classical.choose_spec (strict_one H x) inside
    obtain ⟨t,ht,w,no⟩ := last_change (by omega) inside
    have hw := weight_val ht w no
    have le := Nat.pow_le_pow_right (n:=2) (by decide) (show t ≤ H-1 by omega)
    exact ⟨safe,by rw [show P.step x = _ from rfl,l,hw]; exact le,
      by rw [show P.step x = _ from rfl,f,hw]; omega⟩
  · intro α L g x inside
    change onPath H x L (memory P L g x)
    induction x with
    | zero => exact start α L g
    | succ x ih =>
      have use := (Classical.choose_spec (strict_one H x) inside).2.2.2
      exact use α L _ (ih (by omega))
  · intro x inside
    obtain ⟨_,l,f,_⟩ := Classical.choose_spec (strict_one H x) inside
    exact ⟨l,f⟩

def sumL (P : Program) (H : Nat) :=
  total (fun n => ((P.step (n-1)).map leaves).sum) (2^H-1)
def sumF (P : Program) (H : Nat) :=
  total (fun n => ((P.step (n-1)).map merges).sum) (2^H-1)

theorem compare_total {u v : Nat → Nat} {n : Nat}
    (ok : ∀ i, i+1 ≤ n → u (i+1) ≤ v (i+1)) : total u n ≤ total v n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (ih (fun i le => ok i (by omega))) (ok _ (Nat.le_refl _))

theorem total_lower (ok : Correct (h+1) (h+1) T U P) :
    (h+1)*2^h ≤ sumL P (h+1) ∧
    (h+1)*2^h ≤ sumF P (h+1) + (2^(h+1)-1) := by
  have bnd : ∀ x, x+1 ≤ 2^(h+1)-1 →
      weight (h+1) (x+1) ≤ ((P.step x).map leaves).sum ∧
      weight (h+1) (x+1)-1 ≤ ((P.step x).map merges).sum := by
    intro x hx
    have lt : x+1 < 2^(h+1) := by omega
    obtain ⟨t,ht,w,no⟩ := last_change (by omega) lt
    rw [weight_val ht w no]
    exact pointwise_lower ok lt ht w no
  constructor
  · rw [←strict_total h]
    exact compare_total (fun i hi => (bnd i hi).1)
  · rw [←strict_hash_total h]
    exact Nat.add_le_add_right (compare_total (fun i hi => (bnd i hi).2)) _

theorem total_attained (h : Nat) :
    ∃ P, Correct (h+1) (h+1) (2^h) (2^h-1) P ∧
      sumL P (h+1) = (h+1)*2^h ∧ sumF P (h+1)+(2^(h+1)-1) = (h+1)*2^h := by
  obtain ⟨P,ok,q⟩ := pointwise_attained (h+1)
  have lower := total_lower ok
  refine ⟨P,ok,Nat.le_antisymm ?_ lower.1,Nat.le_antisymm ?_ lower.2⟩
  · rw [←strict_total h]
    exact compare_total (fun i hi => Nat.le_of_eq (q i (by omega)).1)
  · rw [←strict_hash_total h]
    exact Nat.add_le_add_right (compare_total (fun i hi => Nat.le_of_eq (q i (by omega)).2)) _

end Paths.ArrayCode

/-! ## Sessions -/

/-! General output times. Index j is sent once after the indicated
instruction prefix, from a named cell. The prefix descriptions do
not form part of the data memory and outputs are never read.
Exactly the cells d through S-1 cross a boundary. All others are
filled with a copy of cell d, or with an arbitrary blank when d=S.
This also models resident traversal with d=0 and the path in front. -/
namespace Paths.ArrayCode
open Machine RealTime Space

structure Round where
  code : List Command
  time : Nat → Nat
  source : Nat → Nat

abbrev Schedule := Nat → Round

variable {α : Type} {H S d p T U x : Nat} {g : Slots α}

def wipe (d S : Nat) (blank : α) (g : Slots α) : Slots α :=
  fun j => if d ≤ j ∧ j < S then g j else if d < S then g d else blank

def beginRound (Q : Schedule) (S d : Nat) (L : Labels α) (blank : α) (g : Slots α) :
    Nat → Slots α
  | 0 => g
  | x+1 => wipe d S blank (((Q x).code).foldl (execute L) (beginRound Q S d L blank g x))

def endRound (Q : Schedule) (S d : Nat) (L : Labels α) (blank : α) (g : Slots α)
    (x : Nat) := (Q x).code.foldl (execute L) (beginRound Q S d L blank g x)

def sent (r : Round) (L : Labels α) (start : Slots α) (j : Nat) : α :=
  ((r.code.take (r.time j)).foldl (execute L) start) (r.source j)

def Allowed (H p : Nat) (r : Round) :=
  (∀ op ∈ r.code, legal p (2^H) op) ∧
  ∀ j < H, r.time j ≤ r.code.length ∧ r.source j < p

/-- A public schedule with arbitrary work capacity p. Outputs and
boundary contents are constrained for all label algebras. -/
structure Valid (H p S d : Nat) (resident : Bool) (Q : Schedule) : Prop where
  space : d ≤ S ∧ S ≤ p
  paths : resident = true → d = 0 ∧ H ≤ S
  legal : ∀ x, x < 2^H → Allowed H p (Q x)
  values : ∀ (α : Type) (L : Labels α) (blank : α) (g : Slots α) (x : Nat), x < 2^H →
    (∀ j < H, sent (Q x) L (beginRound Q S d L blank g x) j = L.val (sib x j) j) ∧
    (resident = true → onPath H x L (endRound Q S d L blank g x))

def Charged (H : Nat) (Q : Schedule) (cost : Nat → Nat → Prop) :=
  ∀ x, 0 < x → x < 2^H → cost ((Q x).code.map leaves).sum ((Q x).code.map merges).sum

def caps (T U l f : Nat) := l ≤ T ∧ f ≤ U

def together (pre post : List Command) : Round :=
  ⟨pre++post,fun _ => pre.length,id⟩

theorem correct_together {s u z : State} {pre post : List Command}
    (sp : H ≤ S) (L : Labels α) (before : Agree (S+1) g (erase L (pack S s)))
    (a : ∀ cmd ∈ pre, legal (S+1) (2^H) cmd)
    (b : ∀ cmd ∈ post, legal (S+1) (2^H) cmd)
    (first : pre.foldl (execute L) (erase L (pack S s)) = erase L (pack S u))
    (last : post.foldl (execute L) (erase L (pack S u)) = erase L (pack S z))
    (view : View u H x) :
    (∀ j < H, sent (together pre post) L g j = L.val (sib x j) j) ∧
    Agree (S+1) ((pre++post).foldl (execute L) g) (erase L (pack S z)) := by
  have at_path := runs_agree a L before
  rw [first] at at_path
  constructor
  · intro j hj
    simp only [sent,together,List.take_left,id]
    rw [at_path j (by omega),erase,pack,other _ (by omega),view _ hj]
    rfl
  · rw [List.foldl_append]
    have h := runs_agree b L at_path
    rwa [last] at h

theorem allowed_together {pre post : List Command} (sp : H ≤ S)
    (a : ∀ cmd ∈ pre, legal (S+1) (2^H) cmd)
    (b : ∀ cmd ∈ post, legal (S+1) (2^H) cmd) :
    Allowed H (S+1) (together pre post) := by
  constructor
  · intro cmd mem
    rcases List.mem_append.mp mem with r|r
    · exact a _ r
    · exact b _ r
  · intro j hj; simp only [together,List.length_append,id]; omega

theorem wiped {s : State} (L : Labels α) (blank : α)
    (room : d < S) (h : Agree (S+1) g (erase L (pack S s))) :
    Agree (S+1) (wipe d S blank g) (erase L (pack S (reset d s))) := by
  intro j hj
  unfold wipe
  rw [ite_eq_left room]
  by_cases last : j=S
  · subst j
    rw [ite_eq_right (by omega),h d (by omega),erase,erase,pack,pack,
      other _ (by omega),saved]
    rfl
  · rw [erase,pack,other _ last]
    by_cases low : j<d
    · rw [ite_eq_right (by omega),h d (by omega),erase,pack,other _ (by omega)]
      simp [reset,low]
    · rw [ite_eq_left (by omega),h j hj,erase,pack,other _ last,retained _ (by omega)]

end Paths.ArrayCode

/-! ## OutputTrace -/

namespace Paths.ArrayCode
open Machine Space RealTime

variable {H S d T U x l f l' f' : Nat} {s u z : State}

def Sim (H S x : Nat) (s z : State) (r : Round) :=
  Allowed H (S+1) r ∧
  ∀ (α : Type) (L : Labels α) (g : Slots α), Agree (S+1) g (erase L (pack S s)) →
    (∀ j < H, sent r L g j = L.val (sib x j) j) ∧
    Agree (S+1) (r.code.foldl (execute L) g) (erase L (pack S z))

theorem two_phases (sp : H ≤ S) (a : Exec S (2^H) s u l f) (view : View u H x)
    (b : Exec S (2^H) u z l' f') : ∃ r, Sim H S x s z r ∧
      (r.code.map leaves).sum = l+l' ∧ (r.code.map merges).sum = f+f' := by
  obtain ⟨pre,pa,pl,pf,act⟩ := commands (linear_exec (Nat.lt_succ_self S) a)
  obtain ⟨post,pb,ql,qf,done⟩ := commands (linear_exec (Nat.lt_succ_self S) b)
  exact ⟨together pre post,⟨allowed_together sp pa pb,fun _ L _ prev =>
    correct_together sp L prev pa pb (act _ L) (done _ L) view⟩,
    by simp [together,pl,ql],by simp [together,pf,qf]⟩

def prefixClear (S : Nat) (r : Round) : Round :=
  ⟨clearCode (S+1) ++ r.code,fun j => (clearCode (S+1)).length + r.time j,r.source⟩

def StartOK (H S : Nat) (z : State) (r : Round) :=
  Allowed H (S+1) r ∧
  ∀ (α : Type) (L : Labels α) (g : Slots α),
    (∀ j < H, sent r L g j = L.val (sib 0 j) j) ∧
    Agree (S+1) (r.code.foldl (execute L) g) (erase L (pack S z))

theorem independent_start {r : Round} (h : Sim H S 0 (aliasAt initial S) z r) :
    StartOK H S z (prefixClear S r) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro cmd mem
    rcases List.mem_append.mp mem with m|m
    · exact clear_legal _ _ _ m
    · exact h.1.1 _ m
  · intro i hi
    obtain ⟨time,bound⟩ := h.1.2 i hi
    simp only [prefixClear,List.length_append]
    exact ⟨Nat.add_le_add_left time _,bound⟩
  · intro α L g
    have init := cleared L g (S+1)
    have use := h.2 α L ((clearCode (S+1)).foldl (execute L) g) (by rwa [pack_alias])
    constructor
    · intro j hj
      simpa only [sent,prefixClear,List.take_length_add_append,List.foldl_append] using use.1 j hj
    · simp only [prefixClear,List.foldl_append]
      exact use.2

def FixedRun (a : Streamer H S d T U) (r : Nat → Round × State) :=
  StartOK H S (r 0).2 (r 0).1 ∧
  (∀ x, x < 2^H → a.good x (r x).2) ∧
  ∀ x, x+1 < 2^H →
    Sim H S (x+1) (reset d (r x).2) (r (x+1)).2 (r (x+1)).1 ∧
    caps T U (((r (x+1)).1.code).map leaves).sum (((r (x+1)).1.code).map merges).sum

theorem fix_run (sp : H ≤ S) (a : Streamer H S d T U) : ∃ r, FixedRun a r := by
  obtain ⟨u,z,_,_,_,_,first,view,last,init⟩ := a.start (aliasAt initial S)
  obtain ⟨r₀,e,_,_⟩ := two_phases sp first view last
  have boot := independent_start e
  let start : Round × State := (prefixClear S r₀,z)
  have step : ∀ x s, ∃ v : Round × State, x+1 < 2^H → a.good x s →
      a.good (x+1) v.2 ∧ Sim H S (x+1) (reset d s) v.2 v.1 ∧
      caps T U (v.1.code.map leaves).sum (v.1.code.map merges).sum := by
    intro x s
    by_cases valid : x+1 < 2^H ∧ a.good x s
    · obtain ⟨y,⟨_,_,_,_,_,pre,out,post,cl,cf⟩,ok⟩ := a.step x s valid.1 valid.2
      obtain ⟨r,sim,rl,rf⟩ := two_phases sp pre out post
      exact ⟨(r,y),fun _ _ => ⟨ok,sim,rl ▸ cl,rf ▸ cf⟩⟩
    · exact ⟨start,fun lt ok => False.elim (valid ⟨lt,ok⟩)⟩
  let r := Nat.rec (motive:=fun _ => Round × State) start
    (fun x t => Classical.choose (step x t.2))
  have good : ∀ x, x < 2^H → a.good x (r x).2 := by
    intro x inside
    induction x with
    | zero => exact init
    | succ x ih => exact (Classical.choose_spec (step x (r x).2) inside (ih (by omega))).1
  exact ⟨r,boot,good,fun x h =>
    (Classical.choose_spec (step x (r x).2) h (good x (by omega))).2⟩

theorem translate {mode : Bool} (sp : H ≤ S) (a : Streamer H S d T U)
    (strong : mode = true → d=0 ∧ ∀ x s, x < 2^H → a.good x s → View s H x) :
    ∃ Q, Valid H (S+1) S d mode Q ∧ Charged H Q (caps T U) := by
  obtain ⟨r,boot,good,step⟩ := fix_run sp a
  let Q : Schedule := fun x => (r x).1
  have room := a.room
  refine ⟨Q,⟨⟨by omega,by omega⟩,fun h => ⟨(strong h).1,sp⟩,?_,?_⟩,?_⟩
  · intro x hi
    cases x with
    | zero => exact boot.1
    | succ x => exact (step _ hi).1.1
  · intro α L blank g x hi
    have run : (∀ j < H, sent (Q x) L (beginRound Q S d L blank g x) j = L.val (sib x j) j) ∧
        Agree (S+1) (endRound Q S d L blank g x) (erase L (pack S (r x).2)) := by
      induction x with
      | zero => exact boot.2 α L g
      | succ x ih =>
        have nxt := wiped L blank room (ih (by omega)).2
        exact (step _ hi).1.2 α L _ nxt
    refine ⟨run.1,?_⟩
    intro m j hj
    have view := (strong m).2 _ _ hi (good _ hi)
    rw [run.2 j (by omega),erase,pack,other _ (by omega),view _ hj]
    rfl
  · intro x pos hi
    cases x with
    | zero => omega
    | succ x => exact (step _ hi).2

end Paths.ArrayCode

/-! ## OutputBound -/

/-! Any legal order of emissions yields a derivation from retained
cells and the common leaf log. Use a blank outside the tree when
no values cross the boundary. Such a value can never contribute
to a node whose right endpoint is in range. -/
namespace Paths.ArrayCode
open Machine Space RealTime Flow

variable {H p S d x T U : Nat} {Q : Schedule} {c : List Node}
  {y : List Nat} {g : Slots Node}

def leafIndex : Command → Option Nat
  | .leaf _ a => some a
  | _ => none

def calls (r : Round) := r.code.filterMap leafIndex

theorem log_size (code : List Command) :
    (code.filterMap leafIndex).length = (code.map leaves).sum := by
  induction code with
  | nil => rfl
  | cons op more ih =>
    rw [List.filterMap_cons]
    cases op <;> simp [leafIndex,leaves,ih,Nat.add_comm]

def Available (d S H : Nat) (c : List Node) (y : List Nat) (v : Node) :=
  Made c y v ∨ (S ≤ d ∧ 2^H < v.stop)

theorem close_parent {a j : Nat} (l : Available d S H c y ⟨a,j⟩)
    (r : Available d S H c y ⟨a+2^j,j⟩) : Available d S H c y ⟨a,j+1⟩ := by
  have pow := Nat.two_pow_pos j
  unfold Available at *
  simp only [Node.stop,Nat.two_pow_succ] at *
  rcases l with left|h
  · rcases r with right|h
    · exact .inl (.join left right)
    · right; omega
  · right; omega

theorem closed_one {op : Command} (safe : legal p (2^H) op)
    (fresh : ∀ t, leafIndex op = some t → t ∈ y)
    (old : ∀ i < p, Available d S H c y (g i)) :
    ∀ i < p, Available d S H c y (execute guarded g op i) := by
  intro i hi
  cases op with
  | leaf u a =>
    by_cases e : i=u
    · rw [e,execute,at_write]
      exact .inl (.read (.inr (.inr ⟨rfl,fresh a rfl⟩)))
    · rw [execute,away e]; exact old i hi
  | copy j u =>
    by_cases e : i=u
    · rw [e,execute,at_write]; exact old _ safe.1
    · rw [execute,away e]; exact old i hi
  | combine j u a h =>
    by_cases e : i=u
    · rw [e,execute,at_write]
      simp only [guarded]
      split
      · rename_i both
        have l := old _ safe.1
        have r := old _ safe.2
        rw [both.1] at l
        rw [both.2] at r
        exact close_parent l r
      · exact old _ safe.2
    · rw [execute,away e]; exact old i hi

theorem closed_many {r : Round} {code : List Command} (ok : Allowed H p r)
    (sub : code ⊆ r.code) (old : ∀ i < p, Available d S H c (calls r) (g i)) :
    ∀ i < p, Available d S H c (calls r) (code.foldl (execute guarded) g i) := by
  induction code generalizing g with
  | nil => exact old
  | cons op more ih =>
    have mem : op ∈ r.code := sub (by simp)
    have rest : more ⊆ r.code := fun _ h => sub (List.mem_cons_of_mem _ h)
    exact ih rest (closed_one (ok.1 _ mem)
      (fun _ e => List.mem_filterMap.mpr ⟨_,mem,e⟩) old)

def dummy (H : Nat) : Node := ⟨2^H,0⟩

def carried (Q : Schedule) (H S d x : Nat) :=
  cells (endRound Q S d guarded (dummy H) initial (x-1)) d (S-d)

theorem initial_available (pos : 0 < x) (r : Round) :
    ∀ i < p, Available d S H (carried Q H S d x) (calls r)
      (beginRound Q S d guarded (dummy H) initial x i) := by
  intro i _
  cases x with
  | zero => contradiction
  | succ x =>
    change Available _ _ _ (cells (endRound Q S d guarded (dummy H) initial x) d (S-d)) _
      (wipe d S (dummy H) (endRound Q S d guarded (dummy H) initial x) i)
    unfold wipe
    split
    · exact .inl (from_cache _ (in_cells.mpr ⟨i,by omega,by omega,rfl⟩))
    · split
      · exact .inl (from_cache _ (in_cells.mpr ⟨d,by omega,by omega,rfl⟩))
      · right; simp [dummy,Node.stop]; omega

theorem projection (valid : Valid H p S d false Q)
    (price : ∀ x, 0 < x → x < 2^H → ((Q x).code.map leaves).sum ≤ T) :
    Nonempty (Flow.Run H (S-d) T) := by
  refine ⟨⟨carried Q H S d,fun x => calls (Q x),fun _ _ _ => by simp [carried],?_,?_,?_⟩⟩
  · intro x pos hi
    rw [calls,log_size]
    exact price x pos hi
  · intro x pos hi j hj
    have ok := valid.legal x hi
    have hb := (ok.2 j hj).2
    have a := closed_many ok (List.take_subset ((Q x).time j) (Q x).code)
      (initial_available (Q:=Q) (H:=H) (S:=S) (d:=d) pos (Q x)) _ hb
    change Available _ _ _ _ _ (sent _ _ _ _) at a
    have eq := (valid.values _ guarded (dummy H) initial x hi).1 j hj
    rw [eq] at a
    rcases a with r|no
    · exact r
    · exact False.elim (Nat.not_lt_of_ge (sibling_fits hi hj) no.2)
  · intro x pos hi v mem
    have ok := valid.legal x (by omega)
    obtain ⟨j,lo,lt,e⟩ := in_cells.mp mem
    have sp := valid.space
    have a := closed_many ok (fun _ h => h : (Q x).code ⊆ (Q x).code)
      (initial_available (Q:=Q) (H:=H) (S:=S) (d:=d) pos (Q x)) j (by omega)
    rw [e]
    rcases a with r|h
    · exact r
    · omega

end Paths.ArrayCode

/-! ## StreamLimits -/

namespace Paths.ArrayCode
open Machine RealTime Space

variable {H S d p r T U b m k : Nat}

/-- Arbitrary work space, any output order, and only a leaf cap. -/
def Stream (H r T : Nat) := ∃ p S d Q, S-d ≤ r ∧ Valid H p S d false Q ∧
  Charged H Q (fun l _ => l ≤ T)

def StreamWithin (H r p T U : Nat) := ∃ S d Q, S-d ≤ r ∧ Valid H p S d false Q ∧
  Charged H Q (caps T U)

theorem stream_relax (a : StreamWithin H r p T U) : Stream H r T := by
  obtain ⟨S,d,Q,sp,v,bill⟩ := a
  exact ⟨p,S,d,Q,sp,v,fun x h t => (bill x h t).1⟩

theorem stream_bound (kp : 0 < k) (small : m < 2^k) (a : Stream (k+m+1) r (2^k)) :
    Flow.minimum m ≤ r := by
  obtain ⟨p,S,d,Q,sp,v,bill⟩ := a
  exact Nat.le_trans ((Flow.exact_streaming kp small (S-d)).mp (projection v bill)) sp

theorem stream_upper (kp : 0 < k) (small : m < 2^k) (room : Flow.minimum m ≤ r) :
    StreamWithin (k+m+1) r (k+m+1+m+1) (2^k) (2^k-1+m) := by
  unfold Flow.minimum at room
  by_cases sm : m ≤ 1
  · rw [ite_eq_left sm] at room
    obtain ⟨Q,ok,c⟩ := translate (mode:=false) (Nat.le_add_right _ m) (small_device k m sm)
      (by simp)
    exact ⟨_,_,Q,by omega,ok,c⟩
  · rw [ite_eq_right sm] at room
    cases k with
    | zero => omega
    | succ b =>
      obtain ⟨Q,ok,c⟩ := translate (mode:=false) (Nat.le_add_right _ m)
        (flow_device b m small) (by simp)
      exact ⟨height b m+m,b,Q,by unfold height; omega,ok,c⟩

theorem stream_exact (kp : 0 < k) (small : m < 2^k) (r : Nat) :
    Stream (k+m+1) r (2^k) ↔ Flow.minimum m ≤ r :=
  ⟨stream_bound kp small,fun room => stream_relax (stream_upper kp small room)⟩

theorem stream_capped (kp : 0 < k) (small : m < 2^k) (r : Nat) :
    StreamWithin (k+m+1) r (k+m+1+m+1) (2^k) (2^k-1+m) ↔ Flow.minimum m ≤ r :=
  ⟨fun a => stream_bound kp small (stream_relax a),stream_upper kp small⟩

theorem write20 (r : Nat) : Stream 20 r 16 ↔ 32 ≤ r :=
  stream_exact (k:=4) (m:=15) (by decide) (by decide) r

theorem write20_caps (r : Nat) : StreamWithin 20 r 36 16 30 ↔ 32 ≤ r :=
  stream_capped (k:=4) (m:=15) (by decide) (by decide) r

end Paths.ArrayCode

/-! ## ResidentCaps -/

/-! The same interface expresses resident output. Transient cells
are reset to copies of path cell zero at every call. Upper bounds use
just one transient cell. The midpoint bound holds for any number. -/
namespace Paths.ArrayCode
open Machine RealTime Space

variable {H m p T U k x : Nat} {Q : Schedule}

def Resident (H m : Nat) (cost : Nat → Nat → Prop) :=
  ∃ p Q, Valid H p (H+m) 0 true Q ∧ Charged H Q cost

theorem resident_witness (h : 0 < H) (a : Online H m T U) :
    ∃ Q, Valid H (H+m+1) (H+m) 0 true Q ∧ Charged H Q (caps T U) := by
  let dev : Streamer H (H+m) 0 T U := {
    room := by omega
    good := a.good
    start := by
      intro s
      obtain ⟨u,l,f,e,g⟩ := a.boot s
      exact ⟨u,u,l,f,0,0,e,a.visible _ _ (Nat.two_pow_pos H) g,.idle _,g⟩
    step := by
      intro x s inside old
      obtain ⟨u,l,f,e,cl,cf,g⟩ := a.advance x s inside old
      have eq : reset 0 s = cold s := by simp [reset,cold]
      refine ⟨u,⟨u,l,f,0,0,?_,a.visible _ _ inside g,.idle _,cl,cf⟩,g⟩
      rwa [eq]
  }
  exact translate (Nat.le_add_right H m) dev (fun _ => ⟨rfl,a.visible⟩)

theorem witness (kp : 0 < k) (small : m < 2^k) :
    ∃ Q, Valid (k+m+1) (k+m+1+m+1) (k+m+1+m) 0 true Q ∧
      Charged (k+m+1) Q (caps (2^k) (2^k-1+m)) := by
  cases k with
  | zero => omega
  | succ b =>
    exact resident_witness (by omega) (device b m _ _ small (Nat.le_refl _) (Nat.le_refl _))

theorem old_cells (ok : Valid H p (H+m) 0 true Q) (inside : x < 2^H) :
    Shows (endRound Q (H+m) 0 guarded (dummy H) initial x) H x :=
  (ok.values _ guarded (dummy H) initial x inside).2 rfl

/-- Retained-space cut with genuinely unbounded transient capacity. -/
theorem session_cut (valid : Valid (k+m+1) p (k+m+1+m) 0 true Q) :
    Pairs k m ((Q (2^(k+m))).code.map leaves).sum ((Q (2^(k+m))).code.map merges).sum := by
  let H := k+m+1
  let n := 2^(k+m)
  have pos : 0 < n := Nat.two_pow_pos _
  have top : 2^H = n+n := Nat.two_pow_succ _
  have sp : H+m ≤ p := valid.space.2
  have lt : n < 2^H := by omega
  let g := endRound Q (H+m) 0 guarded (dummy H) initial (n-1)
  let u := beginRound Q (H+m) 0 guarded (dummy H) initial n
  have old : Shows g H (n-1) := old_cells valid (by change _ < 2^H; omega)
  have start : u = wipe 0 (H+m) (dummy H) g := by
    have eq : n-1+1 = n := by omega
    change beginRound Q (H+m) 0 guarded (dummy H) initial n = _
    exact (congrArg (beginRound Q (H+m) 0 guarded (dummy H) initial) eq).symm
  have nxt : Shows ((Q n).code.foldl (execute guarded) u) H n := old_cells valid lt
  obtain ⟨f,e,cf⟩ := interpret (valid.legal n lt).1 u
  obtain ⟨a,ex⟩ := with_acc e (u 0)
  obtain ⟨L,F,cl,ef,sim⟩ := ledger ex
  let c := cells g H m
  let P := source (k+m) c
  have base : ∀ j < H+m, P (g j) := by
    intro j hj
    by_cases lo : j<H
    · apply Or.inl
      apply midpoint_old
      rw [old j lo]
      exact ⟨lo,rfl⟩
    · exact .inr (in_cells.mpr ⟨j,by omega,hj,rfl⟩)
  have hp : 0 < H+m := by unfold H; omega
  have init : ∀ j, Paid P L F (u j) := by
    intro j
    apply Paid.pre
    rw [start,wipe,ite_eq_left hp]
    split
    · exact base _ (by omega)
    · exact base _ hp
  have got := sim P L F ⟨fun i _ => init i,init 0⟩ (fun _ t => t) (fun _ t => t)
  have make : ∀ v, east (k+m) v → Paid P L F v := by
    intro v hv
    have q := midpoint_new hv
    have h := got.1 v.ht (by change v.ht < p; have hl : v.ht < H := q.1; omega)
    change Paid _ _ _ ((Q n).code.foldl (execute guarded) u v.ht) at h
    rw [nxt _ q.1,←q.2] at h
    exact h
  have bill := cut_cost (k:=k) (m:=m) c L F (by simp [c]) make
  unfold Pairs at bill ⊢
  rw [cl,ef] at bill
  unfold n at bill cf
  omega

theorem weighted (kp : 0 < k) (small : m < 2^k) (a c B : Nat) :
    Resident (k+m+1) m (fun l f => price a c l f ≤ B) ↔
      price a c (2^k) (2^k-1+m) ≤ B := by
  constructor
  · rintro ⟨p,Q,v,pay⟩
    have pos := Nat.two_pow_pos (k+m)
    have lt : 2^(k+m)<2^(k+m+1) := by rw [Nat.two_pow_succ]; omega
    exact Nat.le_trans (bill_price small (session_cut v) a c) (pay _ pos lt)
  · intro bound
    obtain ⟨Q,v,cap⟩ := witness kp small
    refine ⟨_,Q,v,?_⟩
    intro x pos lt
    obtain ⟨cl,cf⟩ := cap x pos lt
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left a cl)
      (Nat.mul_le_mul_left c (Nat.add_le_add cl cf))) bound

theorem merge_price (kp : 0 < k) (small : m < 2^k) (U : Nat) :
    Resident (k+m+1) m (caps (2^k) U) ↔ 2^k-1+m ≤ U := by
  constructor
  · rintro ⟨p,Q,v,pay⟩
    have pos := Nat.two_pow_pos (k+m)
    have lt : 2^(k+m)<2^(k+m+1) := by rw [Nat.two_pow_succ]; omega
    obtain ⟨l,f⟩ := pay _ pos lt
    exact Nat.le_trans (pareto kp (session_cut v) l) f
  · intro bound
    obtain ⟨Q,v,cap⟩ := witness kp small
    exact ⟨_,Q,v,fun x pos lt =>
      ⟨(cap x pos lt).1,Nat.le_trans (cap x pos lt).2 bound⟩⟩

end Paths.ArrayCode

/-! ## Retention -/

namespace Paths.ArrayCode
open Machine RealTime

variable {k m r T U : Nat}

def Retains (H r T : Nat) := ∃ d, d ≤ r ∧ Resident H d (fun l _ => l ≤ T)

theorem budget (a : Resident (k+m+1) m (fun l _ => l ≤ T)) : 2^k ≤ T := by
  obtain ⟨p,Q,v,c⟩ := a
  have pos := Nat.two_pow_pos (k+m)
  have lt : 2^(k+m)<2^(k+m+1) := by rw [Nat.two_pow_succ]; omega
  have l := c _ pos lt
  have h := session_cut v
  unfold Pairs at h
  rw [Nat.two_pow_succ] at h
  have positive := Nat.two_pow_pos k
  omega

theorem retention (kp : 0 < k) (small : m < 2^k)
    (low : 2^k ≤ T) (high : T < 2^(k+1)) (r : Nat) :
    Retains (k+m+1) r T ↔ m ≤ r := by
  constructor
  · rintro ⟨d,le,alg⟩
    by_cases lt : d<m
    · have eq : k+m+1=k+(m-d)+d+1 := by omega
      rw [eq] at alg
      have req := budget alg
      have ge := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : k+1 ≤ k+(m-d))
      omega
    · omega
  · intro space
    obtain ⟨Q,v,c⟩ := witness kp small
    exact ⟨m,space,_,Q,v,fun x pos lt => Nat.le_trans (c x pos lt).1 low⟩

theorem independent (kp : 0 < k) (fit : k+m+1 ≤ 2^k) (T U : Nat) :
    Resident (k+m+1) m (caps T U) ↔ 2^k ≤ T ∧ 2^k-1+m ≤ U := by
  constructor
  · rintro ⟨p,Q,v,c⟩
    have pos := Nat.two_pow_pos (k+m)
    have lt : 2^(k+m)<2^(k+m+1) := by rw [Nat.two_pow_succ]; omega
    obtain ⟨l,f⟩ := c _ pos lt
    have h := session_cut v
    unfold Pairs at h
    rw [Nat.two_pow_succ] at h
    omega
  · rintro ⟨lt,fu⟩
    obtain ⟨Q,v,c⟩ := witness (m:=m) kp (by omega)
    exact ⟨_,Q,v,fun x pos hi =>
      ⟨Nat.le_trans (c x pos hi).1 lt,Nat.le_trans (c x pos hi).2 fu⟩⟩

theorem retain20 (r : Nat) : Retains 20 r 16 ↔ 15 ≤ r :=
  retention (k:=4) (m:=15) (by decide) (by decide) (by decide) (by decide) r

theorem price20 (a c B : Nat) :
    Resident 20 15 (fun l f => price a c l f ≤ B) ↔ a*16+c*46 ≤ B :=
  weighted (k:=4) (m:=15) (by decide) (by decide) a c B

end Paths.ArrayCode

/-! ## Kernel axiom report -/

#print axioms Paths.resident_lower
#print axioms Paths.streaming_lower
#print axioms Paths.streaming_in_place
#print axioms Paths.Clock.period_step
#print axioms Paths.Clock.select_spec
#print axioms Paths.Clock.aligned_progress
#print axioms Paths.Carry.advance
#print axioms Paths.Bank.simultaneous
#print axioms Paths.Bank.all_deadlines
#print axioms Paths.RealTime.ready_right
#print axioms Paths.RealTime.exact_threshold
#print axioms Paths.Machine.setup
#print axioms Paths.Machine.peak_step
#print axioms Paths.Machine.sharp
#print axioms Paths.Machine.sharp14
#print axioms Paths.Machine.sharp15
#print axioms Paths.Machine.cut_actual
#print axioms Paths.Machine.exact_pair
#print axioms Paths.Machine.exact_box
#print axioms Paths.Machine.weighted_optimum
#print axioms Paths.Machine.strict_rebuild
#print axioms Paths.Machine.strict_step
#print axioms Paths.Machine.strict_lower
#print axioms Paths.Machine.strict_optimum
#print axioms Paths.Machine.weight_val
#print axioms Paths.Machine.strict_total
#print axioms Paths.Machine.strict_hash_total
#print axioms Paths.Clock.choose_correct
#print axioms Paths.Clock.bounded_input
#print axioms Paths.Clock.in_block
#print axioms Paths.Machine.trace_independent
#print axioms Paths.Flow.absent_credit
#print axioms Paths.Flow.slice_credit
#print axioms Paths.Flow.basic_lower
#print axioms Paths.Flow.backwards
#print axioms Paths.Flow.sharp_lower
#print axioms Paths.Machine.stream_log
#print axioms Paths.Machine.of_streamer
#print axioms Paths.Machine.prepare
#print axioms Paths.Machine.resume
#print axioms Paths.Machine.before_emit
#print axioms Paths.Machine.flow_device
#print axioms Paths.Machine.small_device
#print axioms Paths.Flow.exact_streaming
#print axioms Paths.Flow.stream20
#print axioms Paths.Space.occupancy
#print axioms Paths.Space.barrier
#print axioms Paths.Space.peak_lower
#print axioms Paths.Space.frame_walk
#print axioms Paths.Space.strict_walk
#print axioms Paths.Space.route_of_online
#print axioms Paths.Space.exact_retention
#print axioms Paths.Space.exact_peak
#print axioms Paths.Space.peak20
#print axioms Paths.Space.tick_without_scratch
#print axioms Paths.Space.no_scratch
#print axioms Paths.Space.peak_curve
#print axioms Paths.Space.tight_time
#print axioms Paths.Space.tight20
#print axioms Paths.ArrayCode.commands
#print axioms Paths.ArrayCode.moves_walk
#print axioms Paths.ArrayCode.map_exec
#print axioms Paths.ArrayCode.map_strict
#print axioms Paths.ArrayCode.ordinary
#print axioms Paths.ArrayCode.tiny
#print axioms Paths.ArrayCode.service_step
#print axioms Paths.ArrayCode.packed
#print axioms Paths.ArrayCode.spare
#print axioms Paths.ArrayCode.to_route
#print axioms Paths.ArrayCode.realization
#print axioms Paths.ArrayCode.exact_spare
#print axioms Paths.ArrayCode.optimum
#print axioms Paths.ArrayCode.compile
#print axioms Paths.ArrayCode.interpret
#print axioms Paths.ArrayCode.reflect
#print axioms Paths.ArrayCode.equivalence
#print axioms Paths.ArrayCode.semantic
#print axioms Paths.ArrayCode.curve
#print axioms Paths.ArrayCode.free_merges
#print axioms Paths.ArrayCode.semantic_time
#print axioms Paths.ArrayCode.hard20
#print axioms Paths.ArrayCode.fast20
#print axioms Paths.ArrayCode.unlimited20
#print axioms Paths.ArrayCode.pointwise_lower
#print axioms Paths.ArrayCode.pointwise_attained
#print axioms Paths.ArrayCode.total_lower
#print axioms Paths.ArrayCode.total_attained
#print axioms Paths.ArrayCode.two_phases
#print axioms Paths.ArrayCode.fix_run
#print axioms Paths.ArrayCode.translate
#print axioms Paths.ArrayCode.projection
#print axioms Paths.ArrayCode.stream_exact
#print axioms Paths.ArrayCode.stream_capped
#print axioms Paths.ArrayCode.write20
#print axioms Paths.ArrayCode.write20_caps
#print axioms Paths.ArrayCode.witness
#print axioms Paths.ArrayCode.session_cut
#print axioms Paths.ArrayCode.weighted
#print axioms Paths.ArrayCode.merge_price
#print axioms Paths.ArrayCode.retention
#print axioms Paths.ArrayCode.independent
#print axioms Paths.ArrayCode.retain20
#print axioms Paths.ArrayCode.price20

