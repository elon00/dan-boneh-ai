import LeanVerify.Security
namespace LeanVerify
theorem dan_boneh_ai_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : dan_boneh_aiMint st amt val = some st') :
    st'.totalSupply <= dan_boneh_aiMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold dan_boneh_aiMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem dan_boneh_ai_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : dan_boneh_aiMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold dan_boneh_aiMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
