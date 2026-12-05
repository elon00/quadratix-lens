import LeanVerify.Invariants
namespace LeanVerify
theorem quadratix_lens_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : quadratix_lensMint st amt val = none := by
  simp [quadratix_lensMint, hLock]

theorem quadratix_lens_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * quadratix_lensUnitCostWei) : quadratix_lensMint st amt val = none := by
  unfold quadratix_lensMint
  simp [Nat.not_le_of_lt hUnder]

theorem quadratix_lens_zero_owner_rejected (st : ContractState) :
    quadratix_lensAcceptOwner st 0 = none := by
  simp [quadratix_lensAcceptOwner]
end LeanVerify
