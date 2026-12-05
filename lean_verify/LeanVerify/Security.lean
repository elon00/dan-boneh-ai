import LeanVerify.Invariants
namespace LeanVerify
theorem dan_boneh_ai_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : dan_boneh_aiMint st amt val = none := by
  simp [dan_boneh_aiMint, hLock]

theorem dan_boneh_ai_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * dan_boneh_aiUnitCostWei) : dan_boneh_aiMint st amt val = none := by
  unfold dan_boneh_aiMint
  simp [Nat.not_le_of_lt hUnder]

theorem dan_boneh_ai_zero_owner_rejected (st : ContractState) :
    dan_boneh_aiAcceptOwner st 0 = none := by
  simp [dan_boneh_aiAcceptOwner]
end LeanVerify
