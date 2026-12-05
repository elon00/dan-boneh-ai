import LeanVerify.Correctness
namespace LeanVerify
def dan_boneh_aiInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (dan_boneh_aiMint dan_boneh_aiInit 2 (2 * dan_boneh_aiUnitCostWei)).isSome = true := by decide
example : dan_boneh_aiMint { dan_boneh_aiInit with locked := 2 } 1 dan_boneh_aiUnitCostWei = none := by decide
example : dan_boneh_aiAcceptOwner dan_boneh_aiInit 0 = none := by decide
end LeanVerify
