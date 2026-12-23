import EFX4.Diagram
namespace Fair.Diagram
theorem mk_bound {i k : Nat} {p q : Diagram} (hi : i < k)
    (hp : p.upper ≤ k) (hq : q.upper ≤ k) : (mk i p q).upper ≤ k := by
  unfold mk
  split
  · exact hp
  · exact max_le hi (max_le hp hq)

theorem inv_bound {p : Diagram} {k : Nat} (hp : p.upper ≤ k) : p.inv.upper ≤ k := by
  induction p with
  | bot | top => exact Nat.zero_le _
  | node i p q a b =>
    simp only [upper,max_le_iff] at hp
    exact mk_bound hp.1 (a hp.2.1) (b hp.2.2)

theorem meet_bound {p q : Diagram} {k : Nat} (hp : p.upper ≤ k) (hq : q.upper ≤ k) :
    (p.meet q).upper ≤ k := by
  fun_induction meet p q
  · rw [meet]; exact Nat.zero_le _
  · rename_i d _
    cases d <;> rw [meet] <;> first | exact Nat.zero_le _ | simp
  · rename_i d _
    cases d <;> rw [meet] <;> first | exact hq | simp
  · rename_i d _ _
    cases d <;> rw [meet] <;> first | exact hp | simp
  · rename_i i p q j u v h a b
    rw [meet,if_pos h]
    simp only [upper,max_le_iff] at hp
    exact mk_bound hp.1 (a hp.2.1 hq) (b hp.2.2 hq)
  · rename_i i p q j u v h g a b
    rw [meet,if_neg h,if_pos g]
    simp only [upper,max_le_iff] at hq
    exact mk_bound hq.1 (a hp hq.2.1) (b hp hq.2.2)
  · rename_i i p q j u v h g a b
    rw [meet,if_neg h,if_neg g]
    simp only [upper,max_le_iff] at hp hq
    exact mk_bound hp.1 (a hp.2.1 hq.2.1) (b hp.2.2 hq.2.2)

theorem diff_bound {p q : Diagram} {k : Nat} (hp : p.upper ≤ k) (hq : q.upper ≤ k) :
    (p.diff q).upper ≤ k := meet_bound hp (inv_bound hq)
theorem join_bound {p q : Diagram} {k : Nat} (hp : p.upper ≤ k) (hq : q.upper ≤ k) :
    (p.join q).upper ≤ k := inv_bound (meet_bound (inv_bound hp) (inv_bound hq))
theorem xor_bound {p q : Diagram} {k : Nat} (hp : p.upper ≤ k) (hq : q.upper ≤ k) :
    (p.xor q).upper ≤ k := join_bound (diff_bound hp hq) (diff_bound hq hp)

end Fair.Diagram
