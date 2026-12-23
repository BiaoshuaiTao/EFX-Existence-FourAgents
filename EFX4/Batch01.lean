import EFX4.Claims

/-! Check proof data for 1–55. -/
namespace Fair.Four

private def batchData01 : List String :=
  [ include_str "data/001.txt",
    include_str "data/002.txt",
    include_str "data/003.txt",
    include_str "data/004.txt",
    include_str "data/005.txt",
    include_str "data/006.txt",
    include_str "data/007.txt",
    include_str "data/008.txt",
    include_str "data/009.txt",
    include_str "data/010.txt",
    include_str "data/011.txt",
    include_str "data/012.txt",
    include_str "data/013.txt",
    include_str "data/014.txt",
    include_str "data/015.txt",
    include_str "data/016.txt",
    include_str "data/017.txt",
    include_str "data/018.txt",
    include_str "data/019.txt",
    include_str "data/020.txt",
    include_str "data/021.txt",
    include_str "data/022.txt",
    include_str "data/023.txt",
    include_str "data/024.txt",
    include_str "data/025.txt",
    include_str "data/026.txt",
    include_str "data/027.txt",
    include_str "data/028.txt",
    include_str "data/029.txt",
    include_str "data/030.txt",
    include_str "data/031.txt",
    include_str "data/032.txt",
    include_str "data/033.txt",
    include_str "data/034.txt",
    include_str "data/035.txt",
    include_str "data/036.txt",
    include_str "data/037.txt",
    include_str "data/038.txt",
    include_str "data/039.txt",
    include_str "data/040.txt",
    include_str "data/041.txt",
    include_str "data/042.txt",
    include_str "data/043.txt",
    include_str "data/044.txt",
    include_str "data/045.txt",
    include_str "data/046.txt",
    include_str "data/047.txt",
    include_str "data/048.txt",
    include_str "data/049.txt",
    include_str "data/050.txt",
    include_str "data/051.txt",
    include_str "data/052.txt",
    include_str "data/053.txt",
    include_str "data/054.txt",
    include_str "data/055.txt" ]

private theorem verified01 : batch catalog 0 batchData01 = true := by native_decide

theorem extend01 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 0) : Certified G catalog 55 := by
  have result := h.extend verified01
  have countData : batchData01.length = 55 := rfl
  rw [countData] at result
  exact result

end Fair.Four
