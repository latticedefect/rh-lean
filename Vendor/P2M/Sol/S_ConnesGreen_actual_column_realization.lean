import Vendor.P2M.Theorems.Thm_ConnesGreen_columnRealization_iff_membership
import Vendor.P2M.Theorems.Thm_ConnesGreen_actual_column_energy_membership
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_ConnesGreen_actual_column_realization -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
set_option autoImplicit false

theorem solution (t : ℝ) (ht : 0 < t) : ConnesGreen.ColumnRealization t :=
  (ConnesGreen.columnRealization_iff_membership t ht).mpr
    (ConnesGreen.actual_column_energy_membership t ht)
