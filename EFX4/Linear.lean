import EFX4.Resolve

namespace Fair

abbrev RealEnv := Nat → ℝ
abbrev Vec := List (Nat × Int)

namespace Vec

def val (x : RealEnv) (v : Vec) : ℝ := (v.map (fun t => (t.2 : ℝ) * x t.1)).sum

@[simp] theorem val_nil (x : RealEnv) : val x [] = 0 := by simp [val]
@[simp] theorem val_cons (x : RealEnv) (z : Nat × Int) (v : Vec) :
    val x (z :: v) = z.2 * x z.1 + val x v := by simp [val]

def bump (k : Nat) (a : Int) : Vec → Vec
  | [] => [(k,a)]
  | (i,b)::t => if i == k then (i,b+a)::t else (i,b)::bump k a t

theorem val_bump (x : RealEnv) (k : Nat) (a : Int) (v : Vec) :
    val x (bump k a v) = val x v + a * x k := by
  induction v with
  | nil => simp [bump]
  | cons u v ih =>
    rcases u with ⟨i,b⟩
    by_cases hi : i = k
    · subst i; simp [bump]; ring
    · simp [bump,hi,ih,add_assoc]

def madd (w : Vec) (k : Int) (v : Vec) : Vec :=
  v.foldl (fun t p => bump p.1 (k*p.2) t) w

theorem val_madd (x : RealEnv) (w : Vec) (k : Int) (v : Vec) :
    val x (madd w k v) = val x w + k * val x v := by
  induction v generalizing w with
  | nil => simp [madd]
  | cons z v ih =>
    change val x (madd (bump z.1 (k*z.2) w) k v) = _
    rw [ih,val_bump,val_cons,Int.cast_mul]
    ring

def mul (k : Int) (v : Vec) : Vec := v.map (fun p => (p.1, k * p.2))

theorem val_mul (x : RealEnv) (k : Int) (v : Vec) :
    val x (mul k v) = k * val x v := by
  induction v with
  | nil => simp [mul]
  | cons z v ih =>
    change val x ((z.1,k*z.2) :: mul k v) = _
    rw [val_cons,ih,val_cons]; dsimp; rw [Int.cast_mul]; ring

def annihilates (v : Vec) : Bool := v.all (fun p => p.2 == 0)

theorem ann_zero (x : RealEnv) {v : Vec} (h : annihilates v) : val x v = 0 := by
  induction v with
  | nil => rfl
  | cons z v ih =>
    simp [annihilates] at h
    simp [h.1,ih (by simpa [annihilates] using h.2)]

def same (a b : Vec) : Bool := (a == b) || annihilates (madd a (-1) b)

theorem val_same (x : RealEnv) {a b : Vec} (h : same a b) : val x a = val x b := by
  unfold same at h
  simp only [Bool.or_eq_true] at h
  rcases h with e|e
  · rw [eq_of_beq e]
  · have := ann_zero x e
    rw [val_madd,Int.cast_neg,Int.cast_one,neg_mul,one_mul] at this
    exact sub_eq_zero.mp this

def constant (v : Vec) : Int := (v.filter (fun p => p.1 == 0) |>.map Prod.snd).sum

def onlyConstant (v : Vec) : Bool := v.all (fun p => p.2 == 0 || p.1 == 0)

theorem val_constant {x : RealEnv} (h : x 0 = 1) {v : Vec} (hc : onlyConstant v) :
    val x v = constant v := by
  induction v with
  | nil => simp [constant]
  | cons z v ih =>
    rcases z with ⟨i,a⟩
    have hh : (a = 0 ∨ i = 0) ∧ onlyConstant v := by
      simpa [onlyConstant] using hc
    rw [val_cons, ih hh.2]
    by_cases hi : i = 0
    · subst i; simp [constant,h]
    · simp [constant,hi,hh.1.resolve_right hi]

end Vec

abbrev Vectors := Nat → Option Vec

def Meaning (x : RealEnv) (b : BoolEnv) (vs : Vectors) : Prop :=
  ∀ i a, vs i = some a → (b i ↔ Vec.val x a ≤ 0)

abbrev ProofSum := List (Lit × Nat)

def strict (q : ProofSum) : Bool := q.any (fun p => 0 < p.1)

def weighted (vs : Vectors) : ProofSum → Option Vec
  | [] => some []
  | (l,w)::rest => do
    if w == 0 || l == 0 then none else
    let a ← vs l.natAbs
    let z ← weighted vs rest
    return Vec.madd z (if l < 0 then (w : Int) else -(w : Int)) a

def clausify (q : ProofSum) : Clause := q.map Prod.fst

theorem weighted_ok {x : RealEnv} {b : BoolEnv} {vs : Vectors}
    (hm : Meaning x b vs) {q : ProofSum} {v : Vec} (hv : weighted vs q = some v)
    (hn : ¬ Holds b (clausify q)) :
    Vec.val x v ≤ 0 ∧ (strict q → Vec.val x v < 0) := by
  induction q generalizing v with
  | nil =>
    simp [weighted] at hv
    subst v; simp [strict]
  | cons p q ih =>
    rcases p with ⟨l,w⟩
    have bad : ¬ Says b l := fun hl => hn ⟨l,by simp [clausify],hl⟩
    have tail : ¬ Holds b (clausify q) := by
      rintro ⟨t,ht,hs⟩
      exact hn ⟨t, List.mem_cons_of_mem _ ht,hs⟩
    cases ha : vs l.natAbs with
    | none => simp [weighted,ha] at hv
    | some a =>
      cases hz : weighted vs q with
      | none => simp [weighted,hz,ha] at hv
      | some z =>
        simp [weighted,hz,ha] at hv
        obtain ⟨⟨hw,hl⟩,rfl⟩ := hv
        have pos : (0:ℝ) < (w:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw)
        obtain ⟨z0,z1⟩ := ih hz tail
        rw [Vec.val_madd]
        by_cases h : l < 0
        · simp only [Says,h,if_true,not_not] at bad
          have ua := mul_nonpos_of_nonneg_of_nonpos pos.le ((hm _ _ ha).mp bad)
          rw [if_pos h,Int.cast_natCast]
          refine ⟨add_nonpos z0 ua, fun st => add_neg_of_neg_of_nonpos (z1 ?_) ua⟩
          simpa [strict,not_lt_of_ge h.le] using st
        · simp only [Says,h,if_false] at bad
          have ua := mul_neg_of_neg_of_pos (neg_lt_zero.mpr pos) (lt_of_not_ge (mt (hm _ _ ha).mpr bad))
          rw [if_neg h,Int.cast_neg,Int.cast_natCast]
          have f := add_neg_of_nonpos_of_neg z0 ua
          exact ⟨f.le, fun _ => f⟩

def certifies (vs : Vectors) (q : ProofSum) : Bool :=
  match weighted vs q with
  | none => false
  | some v => Vec.onlyConstant v && (0 < Vec.constant v || (Vec.constant v == 0 && strict q))

theorem certifies_ok {x : RealEnv} {b : BoolEnv} {vs : Vectors}
    (h : x 0 = 1) (hm : Meaning x b vs) {q : ProofSum} (hc : certifies vs q) :
    Holds b (clausify q) := by
  by_contra hn
  cases hv : weighted vs q with
  | none => simp [certifies,hv] at hc
  | some v =>
    simp [certifies,hv] at hc
    obtain ⟨a,b⟩ := weighted_ok hm hv hn
    have e := Vec.val_constant h hc.1
    rcases hc.2 with g|⟨g,j⟩
    · have z : (0:ℝ) < (Vec.constant v : ℝ) := Int.cast_pos.mpr g
      exact (not_lt_of_ge a) (e ▸ z)
    · have z := b j
      rw [e,g,Int.cast_zero] at z
      exact lt_irrefl _ z

end Fair
