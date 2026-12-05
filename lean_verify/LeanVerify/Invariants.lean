import LeanVerify.Transitions
namespace LeanVerify
def dan_boneh_aiSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= dan_boneh_aiMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
