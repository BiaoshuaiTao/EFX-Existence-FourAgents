import EFX4.Claims

/-! Check proof data for 161–189. -/
namespace Fair.Four

private def batchData04 : List String :=
  [ include_str "data/161.txt",
    include_str "data/162.txt",
    include_str "data/163.txt",
    include_str "data/164.txt",
    include_str "data/165.txt",
    include_str "data/166.txt",
    include_str "data/167.txt",
    include_str "data/168.txt",
    include_str "data/169.txt",
    include_str "data/170.txt",
    include_str "data/171.txt",
    include_str "data/172.txt",
    include_str "data/173.txt",
    include_str "data/174.txt",
    include_str "data/175.txt",
    include_str "data/176.txt",
    include_str "data/177.txt",
    include_str "data/178.txt",
    include_str "data/179.txt",
    include_str "data/180.txt",
    include_str "data/181.txt",
    include_str "data/182.txt",
    include_str "data/183.txt",
    include_str "data/184.txt",
    include_str "data/185.txt",
    include_str "data/186.txt",
    include_str "data/187.txt",
    include_str "data/188.txt",
    include_str "data/189.txt" ]

private theorem verified04 : batch catalog 160 batchData04 = true := by native_decide

theorem extend04 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 160) : Certified G catalog 189 := by
  have result := h.extend verified04
  have countData : batchData04.length = 29 := rfl
  rw [countData] at result
  exact result

end Fair.Four
