import EFX4.Pool

namespace Fair

def Represents (a : Pool) (e : World) (l : Lit) (p : Prop) :=
  l ≠ 0 ∧ (Says (a.world e).b l ↔ p)

theorem Represents.flip {a : Pool} {e : World} {l : Lit} {p : Prop} (h : Represents a e l p) :
    Represents a e (-l) (¬ p) :=
  ⟨neg_ne_zero.mpr h.1, (says_flip h.1).trans (not_congr h.2)⟩

theorem Represents.congr {a : Pool} {e : World} {l : Lit} {p q : Prop}
    (h : Represents a e l p) (hp : p ↔ q) : Represents a e l q :=
  ⟨h.1,h.2.trans hp⟩

theorem rep_one {a : Pool} (ha : a.valid) (e : World) : Represents a e 1 True :=
  ⟨by decide,iff_true_intro (a.yes ha e)⟩
theorem rep_neg_one {a : Pool} (ha : a.valid) (e : World) : Represents a e (-1) False :=
  ((rep_one ha e).flip).congr (by simp)

namespace Pool

def readVar (a : Pool) (k : Nat) : Option VQ :=
  (a.query (.var k)).map VQ.base

def readBool (a : Pool) (k : Nat) : Option Lit :=
  (a.query (.letter k)).map Int.ofNat

theorem readVar_ok {a : Pool} {k : Nat} {v : VQ} (e : World) (h : a.readVar k = some v) :
    v.eval (a.world e).x = e.x k := by
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [VQ.eval_base]
  exact congrArg Prod.fst (run_at (query_ok hi).2 e)

theorem readBool_ok {a : Pool} {k : Nat} {l : Lit} (e : World) (h : a.readBool k = some l) :
    Represents a e l (e.b k) := by
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
  change Represents a e (i : Int) (e.b k)
  obtain ⟨hn,hk⟩ := query_ok hi
  refine ⟨by exact_mod_cast hn, ?_⟩
  rw [says_nat,run_at hk]; rfl

def atMost (a : Pool) (v : Vec) : Option Lit := do
  if Vec.onlyConstant v then
    return if Vec.constant v ≤ 0 then 1 else -1
  else
    let d := gcdVec v
    let z := canonVec v d
    guard (d != 0 && Vec.same v (Vec.mul (d:Int) z))
    let i ← a.query (.test z)
    return (i:Int)

theorem atMost_ok {a : Pool} {v : Vec} {l : Lit} (ha : a.valid) (e : World)
    (h : a.atMost v = some l) :
    Represents a e l (Vec.val (a.world e).x v ≤ 0) := by
  unfold atMost at h
  split at h
  next hv =>
    simp only [pure,Option.some.injEq] at h
    subst l
    rw [Vec.val_constant (one ha e) hv, Int.cast_nonpos]
    split
    next h' => exact (rep_one ha e).congr (by simp [h'])
    next h' => exact (rep_neg_one ha e).congr (by simp [h'])
  next hv =>
    dsimp only at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,guard,Option.some.injEq] at h
    obtain ⟨_,hg,i,hi,rfl⟩ := h
    have hg' : gcdVec v ≠ 0 ∧ Vec.same v (Vec.mul ((gcdVec v):Int) (canonVec v (gcdVec v))) := by
      split at hg
      · rename_i t; simpa using t
      · contradiction
    obtain ⟨hn,hk⟩ := query_ok hi
    refine ⟨by exact_mod_cast hn, ?_⟩
    rw [says_nat,run_at hk,Cell.interp,Vec.val_same _ hg'.2,Vec.val_mul,Int.cast_natCast]
    have hpos : (0:ℝ) < gcdVec v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg'.1)
    constructor
    · exact mul_nonpos_of_nonneg_of_nonpos hpos.le
    · intro hle
      by_contra hgt
      exact (not_lt_of_ge hle) (mul_pos hpos (lt_of_not_ge hgt))

def le (a : Pool) (p q : VQ) : Option Lit := a.atMost (p.delta q)

theorem le_ok {a : Pool} {p q : VQ} {l : Lit} (ha : a.valid) (e : World)
    (h : a.le p q = some l) :
    Represents a e l (p.eval (a.world e).x ≤ q.eval (a.world e).x) :=
  (atMost_ok ha e (v:=p.delta q) h).congr (VQ.eval_delta _ _ _)

def choose (a : Pool) (l : Lit) (p q : VQ) : Option VQ := do
  if l == 1 then return p
  if l == -1 then return q
  if VQ.same p q then return p
  let u := canonQ p
  let v := canonQ q
  guard (VQ.same p u && VQ.same q v)
  let i ← a.query (.cond l u v)
  return VQ.base i

open Classical in
theorem choose_ok {a : Pool} {u : Lit} {p q w : VQ} (ha : a.valid) (e : World)
    (h : a.choose u p q = some w) :
    w.eval (a.world e).x =
      if Says (a.world e).b u then p.eval (a.world e).x else q.eval (a.world e).x := by
  unfold choose at h
  by_cases h1 : u = 1
  · subst u
    simp at h
    rw [←h,if_pos ((rep_one ha e).2.mpr trivial)]
  by_cases h2 : u = -1
  · subst u
    simp at h
    rw [←h, if_neg ((rep_neg_one ha e).2.mp)]
  by_cases hp : VQ.same p q
  · simp [h1,h2,hp] at h
    rw [←h,VQ.eval_same _ hp,ite_self]
  by_cases hp' : VQ.same p (canonQ p) ∧ VQ.same q (canonQ q)
  · have hg' := hp'
    simp [h1,h2,hp,guard,hp'.1,hp'.2,Option.bind_eq_some_iff] at h
    obtain ⟨i,hi,rfl⟩ := h
    rw [VQ.eval_base]
    change (a.run e i).1 = _
    rw [run_at (query_ok hi).2,Cell.interp,VQ.eval_same _ hg'.1,VQ.eval_same _ hg'.2]
  · simp [h1,h2,hp,guard,hp',failure] at h
end Pool
end Fair
