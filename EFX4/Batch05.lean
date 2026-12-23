import EFX4.Claims

/-! Check proof data for 190–240. -/
namespace Fair.Four

private def batchData05 : List String :=
  [ include_str "data/190.txt",
    include_str "data/191.txt",
    include_str "data/192.txt",
    include_str "data/193.txt",
    include_str "data/194.txt",
    include_str "data/195.txt",
    include_str "data/196.txt",
    include_str "data/197.txt",
    include_str "data/198.txt",
    include_str "data/199.txt",
    include_str "data/200.txt",
    include_str "data/201.txt",
    include_str "data/202.txt",
    include_str "data/203.txt",
    include_str "data/204.txt",
    include_str "data/205.txt",
    include_str "data/206.txt",
    include_str "data/207.txt",
    include_str "data/208.txt",
    include_str "data/209.txt",
    include_str "data/210.txt",
    include_str "data/211.txt",
    include_str "data/212.txt",
    include_str "data/213.txt",
    include_str "data/214.txt",
    include_str "data/215.txt",
    include_str "data/216.txt",
    include_str "data/217.txt",
    include_str "data/218.txt",
    include_str "data/219.txt",
    include_str "data/220.txt",
    include_str "data/221.txt",
    include_str "data/222.txt",
    include_str "data/223.txt",
    include_str "data/224.txt",
    include_str "data/225.txt",
    include_str "data/226.txt",
    include_str "data/227.txt",
    include_str "data/228.txt",
    include_str "data/229.txt",
    include_str "data/230.txt",
    include_str "data/231.txt",
    include_str "data/232.txt",
    include_str "data/233.txt",
    include_str "data/234.txt",
    include_str "data/235.txt",
    include_str "data/236.txt",
    include_str "data/237.txt",
    include_str "data/238.txt",
    include_str "data/239.txt",
    include_str "data/240.txt" ]

private theorem verified05 : batch catalog 189 batchData05 = true := by native_decide

theorem extend05 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 189) : Certified G catalog 240 := by
  have result := h.extend verified05
  have countData : batchData05.length = 51 := rfl
  rw [countData] at result
  exact result

end Fair.Four
