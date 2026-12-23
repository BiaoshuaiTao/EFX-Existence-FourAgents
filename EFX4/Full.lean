import EFX4.Batch01
import EFX4.Batch02
import EFX4.Batch03
import EFX4.Batch04
import EFX4.Batch05
import EFX4.Batch06
import EFX4.Batch07
import EFX4.Batch08
import EFX4.Batch09
import EFX4.Batch10
import EFX4.Batch11
import EFX4.Batch12
import EFX4.Batch13
import EFX4.Batch14
import EFX4.Batch15
import EFX4.Batch16
import EFX4.Batch17
import EFX4.Batch18
import EFX4.Batch19

namespace Fair.Four

theorem checked_main (G : Type) [Fintype G] [DecidableEq G] : Certified G catalog 471 := by
  apply extend18
  apply extend17
  apply extend16
  apply extend15
  apply extend14
  apply extend13
  apply extend12
  apply extend11
  apply extend10
  apply extend09
  apply extend08
  apply extend07
  apply extend06
  apply extend05
  apply extend04
  apply extend03
  apply extend02
  apply extend01
  exact Certified.empty G catalog

theorem checked (G : Type) [Fintype G] [DecidableEq G] : Certified G catalog 484 :=
  extend19 (checked_main G)

end Fair.Four
