import LeanVerify.Transitions
namespace LeanVerify
def quadratix_lensSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= quadratix_lensMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
