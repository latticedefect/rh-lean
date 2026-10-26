WIS_TTOP=70.6 sage wis_nodes.sage inp_eta_20021.npz nodes_eta_20021_t70_p384.npz 384 > nodes_eta_20021_t70_p384.log 2>&1
WIS_TTOP=52.6 sage wis_nodes.sage inp_eta_5003.npz nodes_eta_5003_t52_p384.npz 384 > nodes_eta_5003_t52_p384.log 2>&1
WIS_S0=-1.99 WIS_NS=300 WIS_OUT=eta_5003_wide sage -python wis_zeros.py eta_5003 > /dev/null 2>&1
WIS_S0=-1.99 WIS_NS=300 WIS_OUT=eta_20021_wide sage -python wis_zeros.py eta_20021 > /dev/null 2>&1
WIS_TMAX=69.98 WIS_OUT=eta_20021_t70 sage -python wis_zeros.py eta_20021_t70 > /dev/null 2>&1
WIS_TMAX=51.98 WIS_OUT=eta_5003_t52 sage -python wis_zeros.py eta_5003_t52 > /dev/null 2>&1
