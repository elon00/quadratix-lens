import LeanVerify.Correctness
namespace LeanVerify
def quadratix_lensInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (quadratix_lensMint quadratix_lensInit 2 (2 * quadratix_lensUnitCostWei)).isSome = true := by decide
example : quadratix_lensMint { quadratix_lensInit with locked := 2 } 1 quadratix_lensUnitCostWei = none := by decide
example : quadratix_lensAcceptOwner quadratix_lensInit 0 = none := by decide
end LeanVerify
