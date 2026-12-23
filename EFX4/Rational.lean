import EFX4.Linear
import Mathlib.Tactic.FieldSimp

namespace Fair

structure VQ where
  num : Vec
  pred : Nat
  deriving Inhabited, DecidableEq, Hashable, Repr

namespace VQ

def den (a : VQ) := a.pred + 1
theorem pos (a : VQ) : 0 < a.den := Nat.zero_lt_succ _
theorem rpos (a : VQ) : (0:ℝ) < a.den := Nat.cast_pos.mpr a.pos

noncomputable def eval (x : RealEnv) (a : VQ) : ℝ := Vec.val x a.num / (a.den : ℝ)
def base (i : Nat) : VQ := ⟨[(i,1)],0⟩
def numc (a : Int) : VQ := ⟨[(0,a)],0⟩
def scale (k : Int) (a : VQ) : VQ := ⟨Vec.mul k a.num,a.pred⟩
def divide (m : Nat) (a : VQ) : VQ := ⟨a.num,a.den*(m+1)-1⟩
def add (a b : VQ) : VQ :=
  if a.pred == b.pred then ⟨Vec.madd a.num 1 b.num,a.pred⟩
  else ⟨Vec.madd (Vec.mul b.den a.num) a.den b.num,a.den*b.den-1⟩
def delta (a b : VQ) : Vec :=
  if a.pred == b.pred then Vec.madd a.num (-1) b.num
  else Vec.madd (Vec.mul b.den a.num) (-(a.den:Int)) b.num

@[simp] theorem eval_base (x : RealEnv) (i : Nat) : eval x (base i) = x i := by
  simp [base,eval,den]
@[simp] theorem eval_numc {x : RealEnv} (hx : x 0 = 1) (i : Int) : eval x (numc i) = i := by
  simp [numc,eval,den,hx]
@[simp] theorem eval_scale (x : RealEnv) (k : Int) (a : VQ) :
    eval x (scale k a) = k * eval x a := by
  simp [scale,eval,den,Vec.val_mul,mul_div_assoc]
theorem eval_divide (x : RealEnv) (m : Nat) (a : VQ) :
    eval x (divide m a) = eval x a / ((m:ℝ)+1) := by
  have t : (divide m a).den = a.den*(m+1) := Nat.sub_add_cancel
    (Nat.mul_pos a.pos (Nat.zero_lt_succ _))
  rw [eval,t,eval,div_div, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rfl

theorem eval_add (x : RealEnv) (a b : VQ) :
    eval x (add a b) = eval x a + eval x b := by
  unfold add
  split
  next h =>
    have h' : b.den = a.den := congrArg (·+1) (eq_of_beq h).symm
    rw [eval,eval,eval,h',←add_div]; simp [den,Vec.val_madd]
  next h =>
    have h' : a.den*b.den-1+1 = a.den*b.den := Nat.sub_add_cancel (Nat.mul_pos a.pos b.pos)
    simp only [eval,den,Vec.val_madd,Vec.val_mul,Int.cast_natCast]
    unfold den at h'
    rw [h',Nat.cast_mul]
    have ha := ne_of_gt a.rpos
    have hb := ne_of_gt b.rpos
    unfold den at ha hb
    field_simp
    ring

theorem eval_delta (x : RealEnv) (a b : VQ) :
    Vec.val x (delta a b) ≤ 0 ↔ eval x a ≤ eval x b := by
  unfold delta
  split
  next h =>
    have h' : b.den = a.den := congrArg (·+1) (eq_of_beq h).symm
    rw [eval,eval,h',div_le_div_iff_of_pos_right a.rpos]
    rw [Vec.val_madd,Int.cast_neg,Int.cast_one,neg_mul,one_mul,←sub_eq_add_neg]
    exact sub_nonpos
  next h =>
    rw [eval,eval,div_le_div_iff₀ a.rpos b.rpos]
    rw [Vec.val_madd,Vec.val_mul,Int.cast_neg,Int.cast_natCast,Int.cast_natCast,
      neg_mul,←sub_eq_add_neg, sub_nonpos, mul_comm _ (Vec.val x _),mul_comm _ (Vec.val x _)]

def same (a b : VQ) : Bool :=
  a == b || Vec.annihilates (delta a b)

theorem eval_same (x : RealEnv) {a b : VQ} (h : same a b) :
    eval x a = eval x b := by
  simp only [same,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h|h
  · rw [h]
  have e := Vec.ann_zero x h
  unfold delta at e
  split at e
  next h =>
    have h' : b.den = a.den := congrArg (·+1) (eq_of_beq h).symm
    rw [eval,eval,h']
    rw [Vec.val_madd,Int.cast_neg,Int.cast_one,neg_mul,one_mul,←sub_eq_add_neg] at e
    rw [sub_eq_zero.mp e]
  next h =>
    rw [eval,eval,div_eq_div_iff (ne_of_gt a.rpos) (ne_of_gt b.rpos)]
    rw [Vec.val_madd,Vec.val_mul,Int.cast_neg,Int.cast_natCast,Int.cast_natCast,
      neg_mul,←sub_eq_add_neg] at e
    exact (mul_comm _ _).trans ((sub_eq_zero.mp e).trans (mul_comm _ _))

end VQ

-- Canonicalization supplies only candidates. The arithmetic checker will
-- verify each equality or positive proportionality that it uses.
def gcdVec (v : Vec) (d : Nat := 0) : Nat := v.foldl (fun n p => n.gcd p.2.natAbs) d

def canonVec (v : Vec) (d : Nat) : Vec :=
  ((v.filter (fun p => p.2 != 0)).mergeSort (fun a b => a.1 ≤ b.1)).map
    (fun p => (p.1,p.2/(d:Int)))

def canonQ (a : VQ) : VQ :=
  let d := gcdVec a.num a.den
  ⟨canonVec a.num d, a.den/d-1⟩
end Fair
