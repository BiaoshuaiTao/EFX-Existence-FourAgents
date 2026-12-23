import EFX4.Expr

namespace Fair

/-! For shared universal propositions, the three operations below can be
reassociated and sorted. The hash is used only for ordering. All lookups
will still require equality of the full expressions. -/
namespace Term
open Logic

def nice : Binary → Bool
  | .conj | .disj | .max => true
  | _ => false

def flat (o : Binary) : Snap → List Snap
  | .bin j x y =>
    if o == j then flat o x ++ flat o y else [.bin j x y]
  | x => [x]

def arrange (o : Binary) (x y : Snap) : Snap :=
  let items := (flat o x ++ flat o y).mergeSort (fun a b => hash a ≤ hash b)
  match items with
  | [] => .bin o x y
  | u::us => us.foldr (.bin o) u

def canonical (o : Binary) (x y : Snap) : Snap :=
  if nice o then arrange o x y else .bin o x y

variable {G : Type} [Fintype G] [DecidableEq G]
variable (m : Market G) (u : SetEnv G)

private def test (o : Binary) (r : ℝ) (z : ℝ × Prop) : Prop :=
  match o with
  | .conj => z.2
  | .disj => ¬z.2
  | _ => z.1 ≤ r

private theorem test_join {o : Binary} (h : nice o) (r : ℝ) (x y : ℝ × Prop) :
    test o r (actual.binary o x y) ↔ test o r x ∧ test o r y := by
  cases o <;> first | contradiction | simp [test,max_le_iff]

private theorem test_ext {o : Binary} (h : nice o) (x y a b : ℝ × Prop)
    (e : ∀ r, test o r (actual.binary o x y) ↔ test o r (actual.binary o a b)) :
    actual.binary o x y = actual.binary o a b := by
  cases o <;> first | contradiction | skip
  · simpa [test] using e 0
  · have w := e 0
    simp only [test,act_disj] at w
    simpa using (not_iff_not.mp w)
  · simp only [test,act_max] at e
    rw [act_max,act_max,le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)]

private theorem flat_ne (o : Binary) (x : Snap) : flat o x ≠ [] := by
  induction x <;> first | exact List.cons_ne_nil _ _ | skip
  case bin j x y hx hy =>
    rw [flat]; split <;> simp [hx]

private theorem flat_ok {o : Binary} (h : nice o) (r : ℝ) (x : Snap) :
    (∀ a ∈ flat o x, test o r (a.denote m u)) ↔ test o r (x.denote m u) := by
  induction x <;> try solve | simp [flat]
  case bin j x y hx hy =>
    rw [flat]
    split
    next e =>
      rw [←eq_of_beq e,denote,test_join h,List.forall_mem_append,hx,hy]
    next => simp

private theorem fold_ok {o : Binary} (h : nice o) (r : ℝ) (x : Snap) (xs : List Snap) :
    test o r ((xs.foldr (.bin o) x).denote m u) ↔
      ∀ a ∈ x::xs, test o r (a.denote m u) := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    rw [List.foldr_cons,denote,test_join h,ih]
    simp only [List.forall_mem_cons]
    tauto

theorem canonical_ok (o : Binary) (x y : Snap) :
    (canonical o x y).denote m u = actual.binary o (x.denote m u) (y.denote m u) := by
  unfold canonical
  split
  next h =>
    simp only [arrange]
    have hp := List.mergeSort_perm (flat o x ++ flat o y) (fun a b => hash a ≤ hash b)
    split
    next => rw [denote]
    next a items e =>
      rw [e] at hp
      have key (r : ℝ) : test o r ((items.foldr (.bin o) a).denote m u) ↔
          test o r (actual.binary o (x.denote m u) (y.denote m u)) := by
        rw [fold_ok m u h]
        simp only [hp.mem_iff]
        rw [List.forall_mem_append,flat_ok m u h,flat_ok m u h,test_join h]
      have hl := hp.length_eq
      have h1 : 0 < (flat o x).length := List.length_pos_iff.mpr (flat_ne _ _)
      have h2 : 0 < (flat o y).length := List.length_pos_iff.mpr (flat_ne _ _)
      simp only [List.length_cons,List.length_append] at hl
      cases items with
      | nil => simp at hl; omega
      | cons b bs =>
        simp only [List.foldr_cons,denote] at key ⊢
        exact test_ext h _ _ _ _ key
  next => rw [denote]

end Term
end Fair
