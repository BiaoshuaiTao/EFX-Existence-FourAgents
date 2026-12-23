import EFX4.Claims

/-! Check proof data for 453–468. -/
namespace Fair.Four

private def batchData16 : List String :=
  [ include_str "data/453.txt",
    include_str "data/454.txt",
    include_str "data/455.txt",
    include_str "data/456.txt",
    include_str "data/457.txt",
    include_str "data/458.txt",
    include_str "data/459.txt",
    include_str "data/460.txt",
    include_str "data/461.txt",
    include_str "data/462.txt",
    include_str "data/463.txt",
    include_str "data/464.txt",
    include_str "data/465.txt",
    include_str "data/466.txt",
    include_str "data/467.txt",
    include_str "data/468.txt" ]

private theorem verified16 : batch catalog 452 batchData16 = true := by native_decide

theorem extend16 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 452) : Certified G catalog 468 := by
  have result := h.extend verified16
  have countData : batchData16.length = 16 := rfl
  rw [countData] at result
  exact result

end Fair.Four
