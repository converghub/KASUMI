"""Verify the complete moving-boundary proof graph and the material reconstruction."""

import json
import re
import unittest
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory
from typing import ClassVar

from examples import free_surface as grid
from test_general_records import GraphArticle, anchors
from verify import PROOFS, paths
from verify_example import sources


class FreeSurfaceRecords(GraphArticle, unittest.TestCase):
    entry = "free_result"
    reused: ClassVar[set[str]] = {
        "traction_chain",
        "reaction_acceleration",
        "reaction_riesz",
        "reaction_response",
        "reaction_material",
        "traction_scale",
        "traction_frozen",
        "traction_frame",
        "reaction_load",
        "reaction_shock",
    }
    new_count = 2076
    graph: ClassVar[dict[str, tuple[str, ...]]] = {
        "free_body": (),
        "free_elastic": (),
        "free_tests": (),
        "free_virial": (),
        "free_pde": ("free_body", "free_elastic", "free_tests", "free_virial"),
        "free_dilation": ("free_pde",),
        "free_balance": ("free_pde",),
        "free_labels": ("free_pde",),
        "free_kinetic": ("free_pde",),
        "free_rigidity": (
            "free_dilation",
            "free_balance",
            "free_labels",
            "free_kinetic",
        ),
        "free_transport": ("free_rigidity",),
        "free_profile": ("free_transport",),
        "free_flight": ("free_profile",),
        "free_launch": ("free_flight",),
        "free_sufficient": ("free_launch",),
        "free_spectrum": ("free_launch",),
        "free_bound": ("free_virial",),
        "free_transfer": ("free_launch", "free_bound"),
        "free_map": ("free_profile",),
        "free_jac": ("free_flight", "free_map"),
        "free_necessity": ("free_jac",),
        "free_criterion": (
            "free_sufficient",
            "free_spectrum",
            "free_transfer",
            "free_necessity",
        ),
        "free_launch_time": ("free_criterion",),
        "free_frontier": ("free_launch",),
        "free_geometry": ("free_launch_time", "free_frontier"),
        "free_relative": ("free_profile",),
        "free_estimate": ("free_relative",),
        "free_corrected": ("free_estimate", "free_bound", "free_flight"),
        "free_path": ("free_profile",),
        "free_bootstrap": ("free_corrected", "free_map", "free_path"),
        "free_lifespan": ("free_transport",),
        "free_motion": ("free_bootstrap", "free_jac", "free_lifespan"),
        "free_grid": ("free_motion",),
        "free_contact": ("free_transport",),
        "free_benchmark": ("free_grid", "free_contact"),
        "traction_chain": ("free_pde",),
        "reaction_acceleration": ("free_balance", "free_map"),
        "reaction_riesz": (),
        "reaction_response": ("reaction_acceleration", "reaction_riesz"),
        "reaction_material": ("reaction_response",),
        "traction_scale": ("traction_chain", "reaction_material"),
        "traction_frozen": ("reaction_material",),
        "traction_frame": ("traction_scale", "traction_frozen", "free_motion"),
        "horizon_start": ("free_geometry", "traction_frame"),
        "horizon_energy": ("traction_frame",),
        "horizon_work": ("horizon_energy",),
        "horizon_distance": ("horizon_start", "horizon_work"),
        "horizon_transport": ("horizon_work",),
        "horizon_stability": ("horizon_distance", "horizon_transport"),
        "horizon_inverse": ("free_geometry",),
        "horizon_gradient": ("free_geometry",),
        "horizon_tube": (
            "horizon_start",
            "horizon_work",
            "horizon_inverse",
            "horizon_gradient",
        ),
        "horizon_restart": ("horizon_stability", "horizon_tube"),
        "horizon_criterion": ("horizon_restart",),
        "horizon_shear": ("horizon_start", "free_grid"),
        "horizon_domains": ("horizon_criterion", "horizon_shear"),
        "horizon_grid": ("horizon_criterion", "horizon_shear"),
        "horizon_demo": ("horizon_domains", "horizon_grid", "free_contact"),
        "horizon_readout": ("horizon_demo",),
        "horizon_snapshot": ("horizon_readout",),
        "horizon_entry": ("horizon_start",),
        "horizon_contact": ("horizon_start",),
        "horizon_overlap": ("horizon_entry", "horizon_contact", "horizon_criterion"),
        "horizon_mach": ("horizon_criterion", "horizon_contact"),
        "horizon_touch": ("horizon_overlap", "horizon_mach"),
        "material_common": ("free_elastic",),
        "material_hessian": ("material_common",),
        "material_volume": ("material_common",),
        "material_acoustic": ("material_hessian", "material_volume"),
        "material_support": ("material_volume",),
        "material_potential": ("material_support",),
        "material_stress": ("material_common",),
        "material_repair": (
            "material_acoustic",
            "material_potential",
            "material_stress",
        ),
        "material_transition": ("material_repair",),
        "material_tent": ("material_common",),
        "material_profile": ("material_tent",),
        "material_weak": ("material_profile",),
        "material_layer": ("material_stress", "material_weak"),
        "material_minimax": ("material_profile",),
        "material_equilibrium": ("material_layer", "material_minimax"),
        "material_identify": ("material_equilibrium",),
        "material_pulse": ("material_stress",),
        "material_estimate": ("material_pulse",),
        "material_motion": ("material_pulse",),
        "material_force": ("material_motion",),
        "material_faces": ("material_force",),
        "material_mass": ("material_estimate", "material_faces"),
        "material_loss": ("material_mass",),
        "material_quartic": ("material_support",),
        "material_compatible": (
            "free_necessity",
            "material_repair",
            "material_quartic",
        ),
        "material_record": (
            "material_transition",
            "material_identify",
            "material_loss",
            "material_compatible",
        ),
        "material_replay": ("material_record",),
        "material_cell": ("material_compatible",),
        "material_work": ("material_cell",),
        "material_evolution": ("material_mass",),
        "material_budget": ("material_work", "material_evolution"),
        "material_reading": ("material_budget", "material_layer"),
        "material_measurements": ("material_reading",),
        "material_attain": ("material_cell",),
        "material_sharp": ("material_measurements", "material_attain"),
        "material_floor": ("material_cell",),
        "sweep_line": ("material_compatible",),
        "sweep_interval": ("sweep_line",),
        "sweep_secant": ("sweep_interval",),
        "sweep_formula": ("sweep_line",),
        "reaction_load": (),
        "reaction_shock": ("reaction_load",),
        "sweep_heat": ("reaction_shock",),
        "sweep_operator": ("sweep_secant", "sweep_formula", "sweep_heat"),
        "sweep_solve": ("sweep_operator",),
        "sweep_mesh": ("sweep_interval", "sweep_heat"),
        "sweep_ledger": ("sweep_heat",),
        "sweep_stage": ("sweep_solve", "sweep_mesh", "sweep_ledger"),
        "sweep_run": ("sweep_stage",),
        "sweep_cap": ("sweep_run",),
        "sweep_field": ("sweep_run",),
        "sweep_record": ("sweep_field",),
        "sweep_injection": ("sweep_mesh",),
        "medium_map": ("sweep_line", "reaction_riesz"),
        "medium_inertia": ("medium_map",),
        "medium_observe": ("medium_inertia",),
        "medium_trace": ("medium_inertia",),
        "medium_metric": ("medium_inertia",),
        "medium_physical": ("medium_observe", "medium_trace", "medium_metric"),
        "medium_port": ("sweep_heat", "reaction_riesz", "free_body"),
        "medium_local": (),
        "medium_integral": ("medium_local",),
        "medium_port_lip": ("medium_port", "medium_integral"),
        "medium_cap": ("medium_port", "sweep_cap"),
        "medium_system": ("medium_port_lip", "medium_cap", "medium_metric"),
        "medium_stress": ("medium_map", "medium_integral"),
        "medium_potential": ("medium_stress", "free_body"),
        "medium_ode": (),
        "medium_tube": ("medium_ode",),
        "medium_balance": ("medium_system", "medium_potential", "medium_tube"),
        "medium_energy": ("medium_balance",),
        "medium_residual": ("medium_balance",),
        "medium_geometry": ("medium_map",),
        "medium_interface": ("medium_geometry",),
        "medium_certificate": ("medium_energy", "medium_residual", "medium_interface"),
        "medium_neighborhood": ("medium_local",),
        "medium_limit": (
            "medium_physical",
            "medium_certificate",
            "medium_neighborhood",
        ),
        "medium_range": ("medium_physical",),
        "medium_mach": ("medium_range", "medium_balance"),
        "medium_shear": ("medium_stress",),
        "medium_triangular": ("medium_interface", "medium_shear"),
        "medium_lake": ("medium_triangular", "free_benchmark"),
        "medium_duo": ("medium_lake",),
        "medium_duo_mass": ("medium_duo", "medium_observe", "medium_metric"),
        "medium_duo_sign": ("medium_duo_mass",),
        "medium_duo_inverse": ("medium_duo_sign",),
        "medium_bounded": ("medium_system",),
        "medium_extend": ("medium_tube",),
        "medium_control": ("medium_energy", "medium_bounded", "medium_extend"),
        "medium_collapse": ("medium_control", "medium_triangular"),
        "medium_release": ("medium_collapse",),
        "medium_modes": ("medium_release", "medium_lake"),
        "medium_duo_work": ("medium_duo", "medium_modes"),
        "medium_emission": ("medium_release",),
        "medium_reduction": ("medium_modes", "medium_emission"),
        "medium_duo_law": ("medium_duo_inverse", "medium_duo_work", "medium_reduction"),
        "medium_duo_signal": ("medium_duo", "medium_release"),
        "medium_duo_center": ("medium_duo_law", "medium_duo_signal"),
        "medium_duo_motion": ("medium_duo_center", "medium_physical"),
        "medium_step": ("medium_tube",),
        "medium_mass": ("free_pde",),
        "medium_steps": (
            "medium_step",
            "medium_reduction",
            "medium_certificate",
            "medium_mass",
        ),
        "medium_duo_panel": ("medium_duo_law", "medium_steps"),
        "medium_duo_floors": ("medium_duo_law",),
        "medium_duo_bounds": ("medium_duo_panel", "medium_duo_floors"),
        "medium_dual": ("medium_range",),
        "medium_source": ("medium_dual", "medium_mach", "medium_certificate"),
        "medium_ordinary_trial": ("medium_source",),
        "medium_filter": ("medium_dual", "medium_mach"),
        "medium_removal": ("medium_source", "medium_limit", "medium_filter"),
        "medium_natural": ("medium_source", "medium_control"),
        "medium_weighted": ("medium_dual", "medium_mach"),
        "medium_barrier": ("medium_natural", "medium_weighted", "medium_collapse"),
        "medium_feedback": ("medium_barrier",),
        "medium_probe_range": ("medium_feedback", "medium_collapse"),
        "medium_thin": ("medium_probe_range",),
        "medium_ribbon_curve": (),
        "medium_ribbon": ("medium_duo_mass", "medium_ribbon_curve"),
        "medium_ribbon_work": ("medium_duo_law", "medium_range"),
        "medium_ribbon_trace": ("medium_ribbon_work", "medium_weighted"),
        "medium_mixed_pulse": (
            "medium_ribbon",
            "medium_ribbon_trace",
            "medium_duo_motion",
            "medium_source",
        ),
        "medium_ribbon_tail": ("medium_ribbon_trace", "medium_duo_panel"),
        "medium_ribbon_force": ("medium_ribbon_work", "medium_feedback"),
        "medium_mixed_reduce": (
            "medium_mixed_pulse",
            "medium_ribbon_tail",
            "medium_ribbon_force",
            "medium_feedback",
        ),
        "medium_mixed_panel": ("medium_mixed_reduce", "medium_duo_panel"),
        "medium_invariant": ("medium_collapse",),
        "medium_mixed_path": (
            "medium_mixed_panel",
            "medium_invariant",
            "medium_probe_range",
        ),
        "medium_mixed_motion": ("medium_mixed_path",),
        "medium_ribbon_slope": ("medium_ribbon",),
        "medium_ribbon_gradient": ("medium_ribbon_slope",),
        "medium_mixed_error": ("medium_mixed_motion", "medium_ribbon_gradient"),
        "medium_axial": ("medium_mixed_reduce",),
        "medium_slice": ("medium_lake",),
        "medium_slice_moment": ("medium_slice",),
        "medium_swell_energy": (
            "medium_axial",
            "medium_slice_moment",
            "medium_barrier",
        ),
        "medium_swell_recover": ("medium_swell_energy",),
        "medium_moving_bound": ("medium_natural",),
        "medium_swell_pulse": (
            "medium_swell_recover",
            "medium_moving_bound",
            "medium_mixed_path",
        ),
        "medium_swell_reduce": ("medium_swell_pulse",),
        "medium_swell_path": ("medium_swell_reduce",),
        "medium_swell_limits": ("medium_swell_pulse",),
        "medium_swell_motion": ("medium_swell_limits", "medium_swell_reduce"),
        "medium_wave_field": ("medium_mach", "sweep_heat"),
        "medium_wave_green": ("medium_wave_field",),
        "medium_wave_weak": ("medium_wave_green",),
        "medium_wave_face": ("medium_wave_weak",),
        "medium_wave_volume": ("medium_wave_face",),
        "medium_wave": ("medium_wave_volume",),
        "medium_gain": ("medium_wave_face",),
        "medium_swell_front": ("medium_swell_motion", "medium_wave", "medium_gain"),
        "medium_swell_distance": ("medium_swell_pulse",),
        "medium_swell_sample_mass": ("medium_swell_distance", "medium_swell_reduce"),
        "medium_swell_sample": ("medium_swell_sample_mass",),
        "medium_swell_channels": ("medium_swell_motion",),
        "medium_swell_record": ("medium_swell_sample", "medium_swell_channels"),
        "medium_acc_bulk_laws": ("medium_wave",),
        "medium_acc_state": ("medium_wave",),
        "medium_acc_bulk_rates": ("medium_acc_bulk_laws", "medium_acc_state"),
        "medium_acc_bulk_trace": ("medium_acc_bulk_laws", "medium_acc_state"),
        "medium_acc_bulk": ("medium_acc_bulk_rates", "medium_acc_bulk_trace"),
        "medium_acc_jump_scale": ("medium_wave",),
        "medium_acc_jump": ("medium_acc_state", "medium_acc_jump_scale"),
        "medium_acc_flow": (
            "medium_acc_state",
            "medium_extend",
            "medium_local",
            "medium_cap",
            "medium_ribbon_tail",
        ),
        "medium_acc_bound": ("medium_acc_flow",),
        "medium_acc_reach": ("medium_acc_bound",),
        "medium_acc_layer": ("medium_acc_reach",),
        "medium_acc_inlet": ("medium_acc_layer",),
        "medium_acc_tail": ("medium_acc_layer",),
        "medium_acc_match": (
            "medium_acc_bulk",
            "medium_acc_jump",
            "medium_acc_inlet",
            "medium_acc_tail",
        ),
        "medium_acc_power": ("medium_acc_state",),
        "medium_acc_power_shear": (
            "medium_acc_power",
            "medium_acc_jump",
            "medium_acc_bulk_trace",
        ),
        "medium_acc_bar_local": ("medium_acc_state",),
        "medium_acc_bar": ("medium_acc_bar_local",),
        "medium_acc_ledger": (
            "medium_acc_power_shear",
            "medium_acc_bar",
            "medium_acc_tail",
        ),
        "medium_acc_inverse": ("medium_acc_tail",),
        "medium_acc_unique": ("medium_acc_tail",),
        "medium_acc_system": (
            "medium_acc_match",
            "medium_acc_ledger",
            "medium_acc_inverse",
            "medium_acc_unique",
        ),
        "medium_acc_guard": ("medium_acc_state",),
        "medium_acc_poly": ("medium_acc_guard",),
        "medium_acc_xsign": ("medium_acc_poly",),
        "medium_acc_ssign": ("medium_acc_poly",),
        "medium_acc_cover": (
            "medium_acc_xsign",
            "medium_acc_ssign",
            "medium_acc_inverse",
        ),
        "medium_acc_record": ("medium_acc_system", "medium_acc_cover"),
        "medium_acc_material": ("medium_acc_record",),
        "medium_acc_field_box": ("medium_acc_cover",),
        "medium_acc_field_rates": ("medium_acc_field_box",),
        "medium_acc_field": ("medium_acc_field_rates", "medium_acc_bulk"),
        "medium_acc_observe": ("medium_acc_system",),
        "medium_ann_base": ("medium_acc_system",),
        "medium_ann_flow": ("medium_ann_base",),
        "medium_ann_reach": ("medium_ann_flow",),
        "medium_ann_layer": ("medium_ann_reach",),
        "medium_ann_inlet": ("medium_ann_layer",),
        "medium_ann_tail": ("medium_ann_layer",),
        "medium_ann_unique": ("medium_ann_tail", "medium_acc_unique"),
        "medium_ann_chart": ("medium_ann_tail",),
        "medium_ann_gas_laws": ("medium_acc_bulk_trace",),
        "medium_ann_gas_rates": ("medium_ann_gas_laws", "medium_ann_base"),
        "medium_ann_gas_bulk": ("medium_ann_gas_rates",),
        "medium_ann_gas": ("medium_ann_gas_bulk",),
        "medium_ann_gas_budget_rates": ("medium_ann_gas",),
        "medium_ann_gas_budget": ("medium_ann_gas_budget_rates",),
        "medium_ann_gas_budget_shear": ("medium_ann_gas_budget",),
        "medium_ann_material_motion": ("medium_ann_base",),
        "medium_ann_material_stress": ("medium_ann_base",),
        "medium_ann_material_power": (
            "medium_ann_material_motion",
            "medium_ann_material_stress",
        ),
        "medium_ann_material": ("medium_ann_material_power",),
        "medium_ann_material_loss": ("medium_ann_material",),
        "medium_ann_material_integral": ("medium_ann_material_loss",),
        "medium_ann_material_total": ("medium_ann_material_integral",),
        "medium_ann_axial_motion": ("medium_ann_material_integral",),
        "medium_ann_axial": ("medium_ann_axial_motion",),
        "medium_ann_inverse_det": ("medium_ann_material",),
        "medium_ann_inverse_fit": ("medium_ann_inverse_det",),
        "medium_ann_inverse_noise": ("medium_ann_inverse_fit",),
        "medium_ann_inverse_bounds": ("medium_ann_inverse_noise",),
        "medium_ann_inverse_work": ("medium_ann_inverse_bounds",),
        "medium_ann_inverse_heat": ("medium_ann_inverse_work",),
        "medium_ann_inverse": ("medium_ann_inverse_heat",),
        "medium_ann_ledger": (
            "medium_ann_gas_budget_shear",
            "medium_ann_material_total",
            "medium_ann_axial",
            "medium_ann_inverse",
        ),
        "medium_ann_balance": ("medium_ann_ledger", "medium_ann_tail"),
        "medium_ann_load_model": ("medium_ann_material_motion",),
        "medium_ann_load_match": ("medium_ann_load_model",),
        "medium_ann_load_stress": ("medium_ann_load_model",),
        "medium_ann_load": ("medium_ann_load_match", "medium_ann_load_stress"),
        "medium_ann_system": (
            "medium_ann_inlet",
            "medium_ann_unique",
            "medium_ann_chart",
            "medium_ann_balance",
            "medium_ann_gas",
            "medium_ann_load",
        ),
        "medium_ann_minimax_pair": ("medium_ann_inverse",),
        "medium_ann_minimax": ("medium_ann_minimax_pair",),
        "medium_ann_optimum": ("medium_ann_inverse",),
        "medium_ann_poly": ("medium_acc_guard",),
        "medium_ann_xsign": ("medium_ann_poly",),
        "medium_ann_ssign": ("medium_ann_poly",),
        "medium_ann_midsign": ("medium_ann_poly",),
        "medium_ann_cover": (
            "medium_ann_xsign",
            "medium_ann_ssign",
            "medium_ann_midsign",
            "medium_ann_chart",
            "medium_acc_cover",
        ),
        "medium_ann_field_box": ("medium_ann_cover",),
        "medium_ann_field_rates": ("medium_ann_field_box", "medium_acc_field_rates"),
        "medium_ann_field": ("medium_ann_field_rates", "medium_ann_gas_bulk"),
        "medium_ann_record": ("medium_ann_field",),
        "medium_ann_heatrecord_log": ("medium_ann_ledger",),
        "medium_ann_heatrecord_bands": ("medium_ann_heatrecord_log",),
        "medium_ann_heatrecord": ("medium_ann_heatrecord_bands",),
        "medium_fb_geo": ("medium_ann_load",),
        "medium_fb_shell_base": ("medium_ann_load",),
        "medium_fb_shell": ("medium_fb_shell_base",),
        "medium_fb_model": ("medium_fb_geo", "medium_fb_shell", "medium_extend"),
        "medium_fb_rates": ("medium_fb_model",),
        "medium_fb_energy": ("medium_fb_rates",),
        "medium_fb_growth": ("medium_fb_energy",),
        "medium_fb_smooth": ("medium_fb_model",),
        "medium_fb_trap": ("medium_fb_growth", "medium_fb_smooth"),
        "medium_fb_global": ("medium_fb_trap",),
        "medium_fb_drive": ("medium_fb_model",),
        "medium_fb_core": ("medium_fb_geo",),
        "medium_fb_relative": ("medium_fb_model", "medium_fb_core"),
        "medium_fb_sample": ("medium_fb_drive", "medium_fb_relative"),
        "medium_fb_pulse": ("medium_fb_model",),
        "medium_fb_response": (
            "medium_fb_global",
            "medium_fb_sample",
            "medium_fb_pulse",
        ),
        "medium_fb_integrals": ("medium_fb_global",),
        "medium_fb_heatcap": (
            "medium_fb_sample",
            "medium_fb_global",
            "medium_fb_integrals",
        ),
        "medium_fb_shell_integral": ("medium_fb_shell",),
        "medium_fb_shell_local": ("medium_fb_shell_integral",),
        "medium_fb_shell_bound": ("medium_fb_shell_integral",),
        "medium_fb_axial": ("medium_fb_shell_base", "medium_ann_axial_motion"),
        "medium_fb_ledger": (
            "medium_fb_global",
            "medium_fb_shell_local",
            "medium_fb_shell_bound",
            "medium_fb_axial",
            "medium_fb_core",
        ),
        "medium_fb_caps": (
            "medium_fb_response",
            "medium_fb_heatcap",
            "medium_fb_ledger",
        ),
        "medium_fb_certificate": ("medium_fb_caps",),
        "medium_fb_work": ("medium_fb_ledger", "medium_fb_integrals"),
        "medium_fb_system": ("medium_fb_certificate", "medium_fb_work"),
        "medium_vf_grid_base": ("medium_fb_system",),
        "medium_vf_gas_base": ("medium_vf_grid_base",),
        "medium_vf_gas_rates": ("medium_vf_gas_base",),
        "medium_vf_gas_balance": ("medium_vf_gas_rates",),
        "medium_vf_gas": ("medium_vf_gas_balance",),
        "medium_vf_gas_energy": ("medium_vf_gas",),
        "medium_vf_grid_model": ("medium_vf_grid_base",),
        "medium_vf_grid_force": ("medium_vf_grid_model",),
        "medium_vf_grid": ("medium_vf_grid_force",),
        "medium_vf_grid_limit": ("medium_vf_grid",),
        "medium_vf_radial": ("medium_vf_gas_energy", "medium_vf_grid_limit"),
        "medium_vf_grid_energy": ("medium_vf_gas_energy", "medium_vf_grid_limit"),
        "medium_vf_shock_base": ("medium_fb_model",),
        "medium_vf_shock_flux": ("medium_vf_shock_base",),
        "medium_vf_chart": ("medium_vf_shock_flux",),
        "medium_vf_shear": ("medium_vf_chart",),
        "medium_vf_currents": ("medium_vf_shear",),
        "medium_vf_particles": ("medium_vf_currents",),
        "medium_vf_shock_heat": ("medium_vf_shock_flux",),
        "medium_vf_shock_limit": ("medium_vf_shock_heat",),
        "medium_vf_shock_measure": ("medium_vf_shock_limit", "medium_vf_shear"),
        "medium_vf_shock_entropy": ("medium_vf_shock_measure",),
        "medium_vf_history": ("medium_fb_system",),
        "medium_vf_history_link": ("medium_vf_history", "medium_vf_shock_heat"),
        "medium_vf_taylor": ("medium_fb_system",),
        "medium_vf_tube": ("medium_vf_taylor",),
        "medium_vf_taylor_chain": ("medium_vf_tube",),
        "medium_rv_base": ("medium_vf_radial",),
        "medium_rv_moment": ("medium_rv_base",),
        "medium_rv_grid": (
            "medium_vf_grid_energy",
            "medium_vf_radial",
            "medium_vf_history_link",
        ),
        "medium_rv_grid_limit": ("medium_rv_grid",),
        "medium_rv_continuum": ("medium_rv_moment", "medium_rv_grid_limit"),
        "medium_rv_range": ("medium_rv_base",),
        "medium_rv_clock": ("medium_rv_moment", "medium_rv_range"),
        "medium_rv_separation": ("medium_rv_range",),
        "medium_rv_number_atan": ("medium_rv_moment",),
        "medium_rv_number": ("medium_rv_number_atan",),
        "medium_rv_inverse": (
            "medium_rv_clock",
            "medium_rv_separation",
            "medium_rv_number",
        ),
        "medium_rv_system": ("medium_rv_continuum", "medium_rv_inverse"),
        "medium_rv_parcels_path": ("medium_vf_history",),
        "medium_rv_parcels": ("medium_rv_parcels_path",),
        "medium_rv_asynchronous": ("medium_rv_parcels",),
        "medium_rv_many_base": ("medium_rv_parcels_path",),
        "medium_rv_flips": ("medium_rv_many_base",),
        "medium_rv_many_bounds": ("medium_rv_many_base",),
        "medium_rv_count": ("medium_rv_many_base",),
        "medium_rv_many_path": ("medium_rv_many_base",),
        "medium_rv_attain": (
            "medium_rv_flips",
            "medium_rv_many_bounds",
            "medium_rv_count",
            "medium_rv_many_path",
        ),
        "medium_rv_capacity": ("medium_rv_attain",),
        "medium_gc_homeo_topology": (),
        "medium_gc_homeo": ("medium_map", "medium_gc_homeo_topology"),
        "medium_gc_exterior": ("medium_gc_homeo",),
        "medium_gc_exterior_triangular": ("medium_gc_exterior", "medium_triangular"),
        "medium_gc_kernel": ("medium_physical", "medium_gc_homeo"),
        "medium_gc_kernel_dense": ("medium_gc_kernel", "medium_triangular"),
        "medium_gc_law": ("medium_collapse", "medium_limit"),
        "medium_gc_balance": ("medium_gc_law",),
        "medium_gc_continue": ("medium_gc_balance",),
        "medium_gc_energy": ("medium_potential",),
        "medium_gc_density": ("medium_gc_energy",),
        "medium_gc_critical": ("medium_gc_density",),
        "medium_gc_limit": ("medium_gc_law",),
        "medium_gc_global": (
            "medium_gc_continue",
            "medium_gc_critical",
            "medium_gc_limit",
        ),
        "medium_gc_test": ("medium_gc_global",),
        "medium_gc_separation": ("medium_gc_test",),
        "medium_gc_floor": ("medium_gc_global",),
        "medium_gc_system": (
            "medium_gc_exterior_triangular",
            "medium_gc_kernel_dense",
            "medium_gc_separation",
            "medium_gc_floor",
            "medium_certificate",
            "medium_mach",
        ),
        "medium_gc_box": ("medium_map",),
        "medium_gc_certificate": (
            "medium_gc_global",
            "medium_gc_box",
            "medium_certificate",
            "medium_gc_exterior",
        ),
        "free_result": (
            "free_geometry",
            "free_benchmark",
            "horizon_snapshot",
            "horizon_touch",
            "material_replay",
            "material_sharp",
            "material_floor",
            "sweep_cap",
            "sweep_record",
            "sweep_injection",
            "medium_limit",
            "medium_mach",
            "medium_duo_motion",
            "medium_duo_bounds",
            "medium_ordinary_trial",
            "medium_removal",
            "medium_thin",
            "medium_mixed_error",
            "medium_swell_path",
            "medium_swell_front",
            "medium_swell_record",
            "medium_acc_material",
            "medium_acc_field",
            "medium_acc_observe",
            "medium_ann_system",
            "medium_ann_minimax",
            "medium_ann_optimum",
            "medium_ann_record",
            "medium_ann_heatrecord",
            "medium_fb_system",
            "medium_vf_radial",
            "medium_vf_grid_energy",
            "medium_vf_particles",
            "medium_vf_shock_entropy",
            "medium_vf_history_link",
            "medium_vf_taylor_chain",
            "medium_rv_system",
            "medium_rv_asynchronous",
            "medium_rv_capacity",
            "medium_gc_system",
            "medium_gc_certificate",
        ),
    }

    def test_heat_order_audit(self):
        """The scalar corollary has a separate proof closure and replay."""
        local, _, files = sources("heat_order")
        self.assertEqual(local, [])
        self.assertEqual(list(files), ["heat_order"])
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "formal").mkdir()
            for path in paths(local):
                copyfile(PROOFS / path, root / path)
            (root / "formal" / "CheckedExample.lean").write_bytes(files["heat_order"])
            self.check_audit(
                self.records / "heat-order-audit.txt", ["CheckedExample"], root
            )

    def test_affine_readings(self):
        data = json.loads((self.records / "affine.json").read_bytes())
        self.assertEqual(data["heat"], ["drag", "fluid", "solid", "slip", "shock"])
        self.assertEqual(len(data["runs"]), 8)
        first = data["runs"][0]
        c = first["certificate"]
        trial = first["knots"][-1][0][18:23]
        proof = sources("heat_order")[2]["heat_order"].decode()
        for name, numbers in [("reading", trial), ("rate", c["heat_rates"])]:
            body = proof.split(f"def {name} ", 1)[1].split("\n\n", 1)[0]
            self.assertEqual([int(s) for s in re.findall(r"=> (\d+)", body)], numbers)
        scale = c["scale"]
        self.assertEqual((data["knot_scale"], scale, c["end"]), (2**48, 10**12, "1/8"))
        self.assertEqual((c["epsilon"], c["state_error"][-1]), (44044, 927808))
        self.assertIn(
            "min (927808 / 10^12 : ℝ) (((rate i / 10^12)*(927808 / 10^12) + 44044 / 10^12) * (1/8))",
            proof,
        )
        self.assertIn("reading i / 2^48", proof)
        self.assertEqual(c["common_unresolved"][-1], [[2, 3]])
        self.assertEqual(c["unresolved"][-1], [])
        for case in data["runs"]:
            cert = case["certificate"]
            size = cert["steps"]
            self.assertEqual(len(cert["tube_determinants"]), size)
            self.assertEqual(len(case["knots"]), size + 1)
            self.assertTrue(all(0 < lo <= hi for lo, hi in cert["tube_determinants"]))
            self.assertTrue(all(0 < lo <= hi for lo, hi in cert["curl_z"]))
            self.assertLessEqual(Q(cert["state_error"][-1], scale), Q(cert["radius"]))
            for i, b in enumerate(cert["state_error"]):
                t = Q(cert["end"]) * i / size
                heat = cert["heat_error"][i]
                self.assertEqual(
                    heat,
                    [
                        min(b, -((-t * (cert["epsilon"] + Q(k * b, scale))) // 1))
                        for k in cert["heat_rates"]
                    ],
                )
                y = case["knots"][i][0][18:23]
                unresolved = [
                    [u, v]
                    for u in range(5)
                    for v in range(u + 1, 5)
                    if Q(abs(y[u] - y[v]), 2**48) <= Q(heat[u] + heat[v], scale)
                ]
                self.assertEqual(unresolved, cert["unresolved"][i])

    def test_refinement(self):
        """Section 100 is a mesh experiment, with an enclosure only for N = 8."""
        data = json.loads((self.records / "pulse_refine.json").read_bytes())
        archive = json.loads((self.records / "feedback_verified.json").read_bytes())
        self.assertEqual(data["referenceTicks"], archive["ticks"])
        self.assertEqual(data["window"], [1, 2])
        self.assertEqual(data["heatTime"], 2)
        for case, ref, shift in zip(
            data["cases"], archive["cases"], (0.0126, 0.0170), strict=True
        ):
            self.assertEqual(case["amplitude"], ref["amplitude"])
            rows = case["rows"]
            self.assertEqual([r["cells"] for r in rows], [8, 16, 32, 64, 128, 256])
            self.assertAlmostEqual(rows[-1]["zero"] - rows[0]["zero"], shift, places=4)
            [event] = ref["postPulseZeros"]
            for name, key in (("zero", "time"), ("rate", "rate")):
                lo, hi = event[key]
                self.assertTrue(lo <= Q(rows[0][name]) * archive["ticks"] <= hi)
            for r in rows:
                self.assertEqual(r["steps"], max(32768, r["cells"] ** 2))
                self.assertEqual("reference" in r, r["cells"] == 8)
                self.assertEqual(r["direction"], event["direction"])
                change = r["stepHalving"]
                self.assertTrue(0 <= change["absZeroShift"] < 8e-15)
                self.assertTrue(0 <= change["absRateShift"] < 2.63e-14)
                self.assertGreater(
                    min(r["minVolume"], change["coarseMinVolume"]), 0.00123
                )
                for residual in (r["maxAbsResidual"], change["coarseMaxAbsResidual"]):
                    self.assertEqual(set(residual), {"total", "internal", "mechanical"})
                    self.assertTrue(all(0 <= v < 1.23e-15 for v in residual.values()))
                self.assertEqual(r["heat"]["slip"], 0.375)

    def test_turn_records(self):
        """Check the rounded article intervals with the exact parcel functions."""
        text = (self.records / "rebound.html").read_text()
        sets = json.loads(re.search(r"const mixes=(.+);", text)[1])
        self.assertEqual([len(r["events"]) for r in sets], [1, 3, 5, 2, 1, 3])
        for case in sets:
            turns = list(map(Q, case["turns"]))
            self.assertEqual(Q(case["end"]), 2 * max(turns))
            self.assertLessEqual(len(case["events"]), 2 * len(turns) - 1)
            last = Q(0)
            for e in case["events"]:
                a, b = map(Q, e["time"])
                self.assertTrue(last <= a < b <= Q(case["end"]))
                self.assertLessEqual(b - a, Q("1e-15"))
                for t, k in [(a, "before"), (b, "after")]:
                    value = sum((3 * s - 2 * t) / (1 + (t - s) ** 2) for s in turns)
                    self.assertGreater(value * e[k], 0)
                last = b
        for event, lo in zip(
            sets[1]["events"],
            ["1.735691791", "4.393673128", "16.620635079"],
            strict=True,
        ):
            a, b = map(Q, event["time"])
            self.assertTrue(Q(lo) < a < b < Q(lo) + Q("1e-9"))
        self.assertEqual([e["kind"] for e in sets[3]["events"]], ["touch", "crossing"])
        self.assertEqual(sets[3]["turns"], ["2"] * 5 + ["11"] * 4)

    def test_verified_pulses(self):
        """Check the outward roundings in Sections 88, 90 and 91 as rationals."""
        data = (self.records / "feedback.json").read_bytes()
        report = json.loads((self.records / "feedback_verified.json").read_bytes())
        self.assertEqual(report["record"], sha256(data).hexdigest())
        scale = report["ticks"]
        self.assertEqual(scale, 10**20)
        for case, at, bracket, bounds, lower in zip(
            report["cases"],
            ("35/32", "61/32"),
            (
                ("1.3783531751457", "1.3783531751459"),
                ("1.5589647489098", "1.5589647489100"),
            ),
            (
                (
                    ("2.63e-11", "5.37e-9", "5.32e-9", "2.20e-12"),
                    (".000337", ".02733", ".02709", ".00001244"),
                ),
                (
                    ("2.99e-12", "4.41e-10", "4.24e-10", "1.24e-13"),
                    (".000164", ".003358", ".003285", ".000003133"),
                ),
            ),
            ("0.0268788", "0.00329835"),
            strict=True,
        ):
            witness = case["pressureWitness"]
            self.assertEqual((witness["time"], witness["cell"]), (at, 1))
            self.assertGreaterEqual(Q(witness["lower"], scale), Q(lower))
            [event] = case["postPulseZeros"]
            l, h = event["time"]
            self.assertLessEqual(Q(bracket[0]), Q(l, scale))
            self.assertLessEqual(Q(l, scale), Q(h, scale))
            self.assertLessEqual(Q(h, scale), Q(bracket[1]))
            for name, col in zip(("sampleMax", "linearMax"), bounds, strict=True):
                for k, cap in zip(("radius", "p", "P", "heatL1"), col, strict=True):
                    self.assertLessEqual(Q(case[name][k], scale), Q(cap))
            for k, v in case["polynomialMax"].items():
                self.assertLessEqual(v, 15 if k == "heatL1" else 5)

    def test_feedback_groups(self):
        """Test all cell sets against the pressure budget, independent of RK stages."""
        run = json.loads((self.records / "feedback.json").read_bytes())
        caps = json.loads((self.records / "feedback_certificate.json").read_bytes())
        self.assertEqual((run["cells"], run["steps"], run["end"]), (8, 1024, 2))
        for case, cap, a in zip(run["cases"], caps, (Q(3, 5), Q(-3, 10)), strict=True):
            self.assertEqual((case["amplitude"], Q(cap["amplitude"])), (float(a), a))
            budget = a**2 / (2 * (1 + a))
            self.assertEqual(Q(cap["budget"]), budget)
            self.assertEqual(Q(cap["bulkCap"]), (2 + 16 * budget) ** 2 * budget)
            self.assertEqual(len(case["rows"]), 33)
            for j, row in enumerate(case["rows"]):
                self.assertEqual(Q(row["time"]), Q(j, 16))
                edges = [Q(0), *map(Q, row["Q"])]
                self.assertEqual(len(edges), 9)
                self.assertLessEqual((1 + a) * (edges[-1] - 1) ** 2, a**2 * edges[-1])
                groups = [(Q(0), Q(0))]
                for i in range(8):
                    volume = (edges[i + 1] - edges[i]) / 2
                    self.assertGreater(volume, 0)
                    groups += [(v + volume, v0 + Q(1, 16)) for v, v0 in groups]
                self.assertEqual(len(groups), 256)
                for v, v0 in groups:
                    self.assertLessEqual((v - v0) ** 2, budget * v)
                heat = row["heat"]
                e = Q(row["energy"]) - Q(3, 8) * Q(row["u"]) ** 2 + edges[-1] / 2 - 1
                spent = sum(Q(heat[k]) for k in ("drag", "liquid", "solid"))
                self.assertLessEqual(e + spent, budget)
                self.assertLessEqual(Q(heat["bulk"]), (2 + 16 * budget) ** 2 * e)
                self.assertEqual(Q(heat["slip"]), Q(3, 16) * row["time"])

    def test_ring_record(self):
        """The compiled record constants bind the nine nominal binary64 values."""
        root = self.records.parents[1] / "examples"
        raw = (self.records / "annulus.json").read_bytes()
        data = json.loads(raw)
        self.assertEqual((data["mach"], data["time"], data["steps"]), (2, 1.25, 512))
        proof = (root / "medium_ann_record.lean").read_text()
        wall = proof[proof.index("def savedB") : proof.index("structure RingReading")]
        heat = (root / "medium_ann_heatrecord.lean").read_text()
        five = heat[heat.index("def savedFive") : heat.index("def savedLimit")]
        fields = ("b", "P", "q", "wallP", "shock", "drag", "liquid", "solid", "slip")
        self.assertEqual(
            list(map(Q, re.findall(r"-?\d+/\d+", wall + five))),
            [Q(data["budget"][k]["rk"]) for k in fields],
        )
        cert = json.loads((self.records / "annulus_certificate.json").read_text())
        self.assertEqual(cert["recordSha256"], sha256(raw).hexdigest())
        polys = (root / "medium_ann_poly.lean").read_bytes()
        self.assertEqual(cert["polynomialsSha256"], sha256(polys).hexdigest())
        self.assertEqual(cert["overlappingIntervals"], 33 * 6 + 4 + 5 + 6)
        self.assertEqual(cert["absoluteErrorUnit"], "1e-16")
        self.assertLessEqual(cert["wall"]["b"], 161000)
        self.assertLessEqual(max(cert["sampleMax"].values()), 3550000)
        self.assertLessEqual(cert["heatSum"], 113000)
        self.assertLessEqual(cert["inverseKnownGeometry"]["fiveHeatSum"], 12890000000)
        self.assertEqual(cert["heat"]["slip"], 0)
        self.assertEqual(cert["heat"]["shock"], 0)

    def test_accelerating_record(self):
        """Bind the seven exact binary64 readings to the audited theorem."""
        root = self.records.parents[1] / "examples"
        proof = (root / "medium_acc_record.lean").read_text()
        constants = proof[proof.index("def measuredB") : proof.index("def radiusHeat")]
        raw = (self.records / "driven.json").read_bytes()
        data = json.loads(raw)
        self.assertEqual((data["mach"], data["time"], data["steps"]), (2, 1, 512))
        self.assertTrue(data["validContact"])
        self.assertEqual(data["contactInterval"]["start"], 0.5)
        values = [data["budget"][k]["rk"] for k in ("b", "wallP")]
        heats = data["contactInterval"]["budget"]
        values.extend(
            heats[k]["rk"]
            for k in ("shock", "damperA", "damperB", "damperC", "damperD")
        )
        # The code writes shortest round-tripping decimals. Recover the floats
        # before converting to rationals. Parsing as decimal fractions differs.
        self.assertEqual(
            list(map(Q, re.findall(r"\d+/\d+", constants))), list(map(Q, values))
        )
        summary = json.loads((self.records / "driven_certificate.json").read_text())
        self.assertEqual(summary["recordSha256"], sha256(raw).hexdigest())
        polys = (root / "medium_acc_poly.lean").read_bytes()
        self.assertEqual(summary["polynomialsSha256"], sha256(polys).hexdigest())
        self.assertEqual(summary["overlappingIntervals"], 205)
        self.assertEqual(summary["absoluteErrorUnit"], "1e-16")
        self.assertEqual(summary["heat"]["shock"], 0)
        self.assertLessEqual(summary["heatSum"], 4400000)
        self.assertLessEqual(summary["wall"]["b"], 8100000)
        self.assertLessEqual(summary["wall"]["wallP"], 16200000)

    def test_compressed_snapshot(self):
        """Match the 11 displayed entries to the numbers in the proof."""
        data = json.loads((self.records / "swell.json").read_text(), parse_float=Q)
        self.assertEqual((data["mach"], data["time"], data["steps"]), (2, 2, 4096))
        self.assertEqual(
            [r["time"] for r in data["frames"]], [Q(i, 32) for i in range(65)]
        )
        last = data["frames"][-1]
        src = self.records.parents[1] / "examples"
        a = (src / "medium_swell_sample.lean").read_text()
        b = (src / "medium_swell_record.lean").read_text()
        trial = re.findall(r"^def sample[QV] := (.*)$", a, re.MULTILINE)
        self.assertEqual(len(trial), 2)
        trial.append(re.search(r"^def sampleLoss .* := (.*)$", b, re.MULTILINE)[1])
        trial.append(re.search(r"\|\(x 2\)\.2\.2\.2\.1 - (\d+/1000000)\|", b)[1])
        values = [int(i) for i in re.findall(r"(-?\d+)/1000000", " ".join(trial))]
        keys = ("a", "b", "h", "x", "y", "c", "drag", "fluid", "solid", "slip", "shock")
        self.assertEqual(values, [round(last[k] * 10**6) for k in keys])
        d, f, s, l = values[6:10]
        self.assertEqual(16 * s + 3 * l - 12 * d - 4 * f, -2)
        self.assertGreater(data["minJ"], Q(".967567"))
        self.assertLess(data["minJ"], Q(".967568"))
        self.assertLess(data["maxAbsBalance"], Q("2.402e-10"))
        self.assertGreater(data["maxAbsBalance"], Q("2.401e-10"))
        self.assertEqual(
            [round(last[k] * 10**6) for k in ("a", "b", "h")], [-32274, 82874, 103266]
        )
        upper = [
            int(v)
            for v in re.findall(
                r"(\d+)/1000000",
                re.search(r"^def sampleRadius .* := (.*)$", b, re.MULTILINE)[1],
            )
        ]
        upper.append(int(re.search(r"- 3617/1000000\| ≤ (\d+)/1000000", b)[1]))
        self.assertEqual(upper, [221172, 267555, 172613, 320827, 246383])
        # Confirm each reported ceiling also follows from the uniform rate shares.
        for y, e, c in zip(values[6:], upper, (33, 41, 26, 48, 37), strict=True):
            self.assertGreaterEqual(
                Q(e, 10**6), max(Q(y, 10**6), Q(c, 148) - Q(y, 10**6))
            )

    def test_active_lake(self):
        """Enclose every entry of Tables 11 and 12 at the published resolution."""
        run = json.loads((self.records / "mixed.json").read_text())
        self.assertEqual(
            (run["mach"], run["time"], run["steps"], run["modes"], run["bits"]),
            ("2", "1/32", 512, 5, 112),
        )
        scale = 1 << run["bits"]
        a, b = [run[case] for case in ("active", "control")]
        self.assertGreater(Q(a["closingLower"], scale), Q(".322"))
        x, y = a["frames"][-1], b["frames"][-1]
        for key, lo, hi, ctl, cth, lower, upper in (
            (
                "drag",
                "12.25628",
                "12.25630",
                "12.75966",
                "12.75968",
                "3.9450",
                "3.9452",
            ),
            (
                "fluid",
                "47.76073",
                "47.76077",
                "49.72598",
                "49.72601",
                "3.9521",
                "3.9522",
            ),
            (
                "solid",
                "18.95201",
                "18.95203",
                "19.73098",
                "19.73099",
                "3.9478",
                "3.9480",
            ),
            (
                "slip",
                "11.62868",
                "11.62870",
                "12.10808",
                "12.10809",
                "3.9592",
                "3.9594",
            ),
            (
                "shock",
                "3540.092",
                "3540.097",
                "3689.510",
                "3689.514",
                "4.0497",
                "4.0499",
            ),
        ):
            with self.subTest(key=key):
                for pair, left, right in ((x[key], lo, hi), (y[key], ctl, cth)):
                    self.assertLessEqual(Q(left) * scale, 10**6 * pair[0])
                    self.assertLessEqual(10**6 * pair[1], Q(right) * scale)
                self.assertGreaterEqual(100 * (1 - Q(x[key][1], y[key][0])), Q(lower))
                self.assertLessEqual(100 * (1 - Q(x[key][0], y[key][1])), Q(upper))
                self.assertLess(
                    1000 * a["coarseFinal"][key][1], 987 * b["coarseFinal"][key][0]
                )
        for key, lower, upper in (
            ("mechanical", ".00960444", ".00960446"),
            ("input", ".02822367", ".02822369"),
            ("rev", ".01498853", ".01498855"),
            ("balance", "-1.25e-8", "1.20e-8"),
        ):
            self.assertLessEqual(Q(lower) * scale, x[key][0])
            self.assertLessEqual(x[key][1], Q(upper) * scale)
        for key, limit in (
            ("positionRadius", "9.70e-11"),
            ("velocityRadius", "5.71e-9"),
            ("gradientRadius", "1.51e-9"),
            ("rateGradientRadius", "8.79e-8"),
        ):
            self.assertLess(Q(x[key], scale), Q(limit))

    def test_scalar_refinement(self):
        # Independent of the state dimension and the material proof graph.
        formal, _, examples = sources("duo_taylor")
        self.assertEqual(formal, [])
        self.assertEqual(list(examples), ["duo_taylor"])
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "formal").mkdir()
            for path in paths(formal):
                copyfile(PROOFS / path, root / path)
            entry = root / "formal/CheckedExample.lean"
            entry.write_bytes(examples["duo_taylor"])
            self.assertEqual(
                anchors(entry),
                [
                    f"Kasumi.FreeBoundary.Medium.{t}"
                    for t in ("backward_rate", "cubic_panel")
                ],
            )
            self.check_audit(
                self.records / "taylor-audit.txt", ["CheckedExample"], root
            )

    def test_duo_observations(self):
        """Check the published resolution and the rounded intervals in Tables 9–10."""
        runs = json.loads((self.records / "duo-study.json").read_text())
        self.assertEqual(
            [(r["alpha"], r["steps"]) for r in runs],
            [(0, 512), (1, 512), (4, 1024), (5, 512)],
        )
        fields = ("drag", "fluid", "solid", "slip", "shock")
        scale = 1 << 112
        for r, (center, edge) in zip(
            runs,
            [
                (100214277, 199583044),
                (100048215, 199846775),
                (100000929, 199927262),
                (99997165, 199934967),
            ],
            strict=True,
        ):
            self.assertEqual((r["bits"], r["time"], r["order"]), (112, "1/4", 3))
            self.assertEqual(len(r["frames"]), 17)
            for f in r["frames"][1:]:
                a, b = f["balance"]
                self.assertLessEqual(a, 0)
                self.assertGreaterEqual(b, 0)
                self.assertLess(2 * max(-a, b), min(f[k][0] for k in fields))
            final = r["frames"][-1]
            for key, lo in (("center", center), ("edge", edge)):
                a, b = final[key]
                self.assertTrue(
                    lo * scale <= a * 10**8 <= b * 10**8 <= (lo + 1) * scale
                )
        last = runs[0]["frames"][-1]
        for key, (lo, hi) in zip(
            (*fields, "balance"),
            [
                ("23.70953", "23.70955"),
                ("89.13241", "89.13245"),
                ("1.66917", "1.66919"),
                ("204.77910", "204.77912"),
                ("0.54030", "0.54031"),
                ("-0.000666", "0.000663"),
            ],
            strict=True,
        ):
            a, b = last[key]
            self.assertTrue(
                Q(lo) * scale <= a * 10**6 <= b * 10**6 <= Q(hi) * scale, key
            )
        self.assertLess(last["surfaceRadius"] * 10**14, 9756 * scale)
        self.assertLess(last["velocityRadius"] * 10**13, 4192 * scale)
        self.assertLess(812 * max(map(abs, last["balance"])), last["shock"][0])

    def test_sweep_intervals(self):
        # Read endpoints independently of the simulation and its interval class.
        record = json.loads((self.records / "sweep.json").read_text())
        fields = json.loads((self.records / "sweep-fields.json").read_text())
        frame = record["frames"][-1]
        self.assertEqual(fields["bits"], record["bits"])
        scale = 1 << record["bits"]
        for name, count in [
            ("q", 3 * record["nodes"]),
            ("v", 3 * record["nodes"]),
            ("J", record["elements"]),
        ]:
            pairs = fields[name]
            self.assertEqual(len(pairs), count)
            self.assertTrue(
                all(type(a) is int and type(b) is int and a <= b for a, b in pairs)
            )
            self.assertEqual(
                max((b - a + 1) // 2 for a, b in pairs), frame[f"max_{name}_radius"]
            )
        self.assertEqual(min(a for a, _ in fields["J"]), frame["min_J"])
        self.assertEqual(max(b for _, b in fields["J"]), frame["max_J"])
        self.assertTrue(0 < frame["min_J"] and frame["row_upper"] < scale)
        initial = record["frames"][0]["energy"]
        for i, row in enumerate(record["frames"][1:], 1):
            self.assertEqual(row["step"], i)
            self.assertTrue(all(0 < a <= b for a, b in row["heat"]))
            self.assertEqual(len(row["heat"]), 5)
            residual = [
                row["energy"][j]
                - initial[1 - j]
                + sum(x[j] for x in row["heat"])
                + row["rev"][j]
                - row["input"][1 - j]
                for j in (0, 1)
            ]
            self.assertEqual(residual, row["closure"])
            self.assertLessEqual(residual[0], 0)
            self.assertGreaterEqual(residual[1], 0)
        self.assertEqual(
            set(record["controls"]),
            {"no_swirl", "no_shear", "no_feedback", "stationary_inlet"},
        )
        for ctl in record["controls"].values():
            tests = ctl["witness"]
            items = [
                tests[k] for k in ("gas", "water", "solid", "surface", "mach")
            ] + tests["heat"]
            self.assertEqual(len(items), 10)
            for item in items:
                a, b = item["main"]
                c, d = item["control"]
                self.assertEqual(max(c - b, a - d), item["gap"])
                self.assertGreater(item["gap"], 0)
            for key in ("water", "gas", "solid", "surface"):
                w = tests[key]
                self.assertEqual(
                    w["main"], fields["q" if key == "surface" else "v"][w["index"]]
                )
            for i, item in enumerate(tests["heat"]):
                self.assertEqual(item["main"], frame["heat"][i])
                self.assertEqual(item["control"], ctl["final"]["heat"][i])
        self.assertGreater(record["refinement"]["difference"]["v"][0], scale // 1000)

    def test_sweep_study(self):
        data = json.loads((self.records / "sweep-study.json").read_text())
        rows = data["study"]
        self.assertEqual(
            [(r["parameters"]["grid"], r["denominator"]) for r in rows],
            [(4, 64), (4, 128), (8, 64), (8, 128)],
        )
        for r in rows:
            self.assertEqual(r["gain"], "0")
            self.assertEqual(Q(r["steps"], r["denominator"]), Q(3, 32))
            witness = r["witness"]["away"]
            self.assertGreater(witness["gap"], 0)
            a, b = witness["main"]
            c, d = witness["control"]
            self.assertEqual(max(c - b, a - d), witness["gap"])
            for model in ("soft", "stiff"):
                self.assertLess(r[model]["row_upper"], 1 << data["bits"])
                self.assertGreater(r[model]["min_J"], 0)

    def test_reconstruction(self):
        rows = list(grid.nodes())
        self.assertEqual(len(rows), 17 * 33 * 17)
        self.assertEqual({row[3] for row in rows}, {0, 1, 2})
        maximum = (Q(1, 512), Q(1, 256))
        self.assertEqual(tuple(max(row[i] for row in rows) for i in (5, 6)), maximum)
        witness = (0, Q(1, 16), 0)
        self.assertEqual([row[-2:] for row in rows if row[2] == witness], [maximum])
        self.assertEqual(grid.sample(Q(-1, 2), Q(-1, 2), Q(0))[3], 2)
        for p, u, label, _, _, dx, du in rows:
            x, y, z = label
            reference = (x + y * y if y > 0 else x, y, z)
            self.assertEqual(
                du, max(abs(a - b) for a, b in zip(u, reference, strict=True))
            )
            self.assertEqual(
                dx,
                max(
                    abs(a - b - c / 2)
                    for a, b, c in zip(p, label, reference, strict=True)
                ),
            )
            self.assertEqual((dx, du), maximum if y > 0 and (16 * y) % 2 else (0, 0))

    def test_vtk_receipt(self):
        expected = (self.records / "benchmark.sha256").read_text().split()[0]
        self.assertEqual(sha256(grid.vtk().encode("ascii")).hexdigest(), expected)
        with self.assertRaises(ValueError):
            grid.sample(Q(0), Q(2), Q(0))
        with self.assertRaises(ArithmeticError):
            grid.exact(Q(1, 3))


def spatial_graph():
    """Share the audited dependencies without cloning their declarations."""
    edges = FreeSurfaceRecords.graph | {
        "medium_tail_flat": ("medium_collapse",),
        "medium_tail_layers": ("medium_gc_system",),
        "medium_tail_criterion": ("medium_tail_flat", "medium_tail_layers"),
        "medium_tail_slab": ("medium_tail_layers",),
        "medium_tail_axial": ("medium_tail_criterion", "medium_tail_slab"),
        "medium_tail_wedge": ("medium_tail_axial",),
        "medium_tail_projection": ("medium_gc_certificate",),
        "medium_tail_gap": ("medium_gc_certificate",),
        "medium_tail_certificate": ("medium_tail_projection", "medium_tail_gap"),
        "medium_tail_compact": ("medium_tail_certificate",),
        "medium_tail_ritz": ("medium_tail_certificate",),
        "medium_tail_limit": ("medium_tail_ritz", "medium_limit"),
        "medium_tail_curve": ("medium_tail_ritz",),
        "medium_tail_galerkin": ("medium_tail_limit", "medium_tail_curve"),
        "medium_tail_energy": ("medium_tail_galerkin",),
        "medium_tail_series": ("medium_map",),
        "medium_tail_factorial": ("medium_tail_series",),
        "medium_tail_kernel": (
            "medium_tail_flat",
            "medium_tail_series",
            "medium_tail_factorial",
            "medium_gc_exterior",
            "medium_tail_projection",
        ),
        "medium_tail_modes": ("medium_tail_kernel", "medium_release"),
        "medium_tail_shear": ("medium_tail_certificate", "medium_tail_kernel"),
        "medium_tail_readings": ("medium_tail_shear",),
        "spatial_result": (
            "medium_tail_wedge",
            "medium_tail_compact",
            "medium_tail_energy",
            "medium_tail_modes",
            "medium_tail_readings",
        ),
    }
    ordered = {}

    def visit(node):
        if node not in ordered:
            for child in edges[node]:
                visit(child)
            ordered[node] = edges[node]

    visit("spatial_result")
    return ordered


class SpatialRecords(GraphArticle, unittest.TestCase):
    entry = "spatial_result"
    paper = "free_result"
    marker = "spatial"
    graph: ClassVar = spatial_graph()
    reused: ClassVar = set(graph).intersection(FreeSurfaceRecords.graph)
    new_count = 120

    def test_endpoint_witnesses(self):
        """Recompute every centre in the three conditional Lean corollaries."""
        data = json.loads((self.records / "spatial.json").read_bytes())
        lean = (self.records.parents[1] / "examples/medium_tail_readings.lean").read_text()
        coarse, fine = (data["cases"][i] for i in (0, 4))
        self.assertEqual((data["scale"], data["ticks"]), (2**48, 10**12))
        self.assertEqual((coarse["degree"], fine["degree"], fine["state"]), (6, 15, 89))
        self.assertEqual(coarse["balance"], [0, 1])
        self.assertIn("|discrepancy S q v z| ≤ 1 / 10^12", lean)
        self.assertEqual(lean.count("Enclosed S x y 3 (89 / 10^12)"), 3)

        def states(c):
            self.assertEqual((c["mach"], c["end"]), ("2", "1/32"))
            d = c["degree"] + 1
            self.assertEqual(c["knots"][0][0][:d], [0] * d)
            self.assertEqual(
                [Q(j, data["scale"]) for j in c["knots"][0][0][d:]],
                [Q(-1, 2), Q(1, 2), Q(-1, 4), Q(1, 8)] + [0] * (d + 3),
            )
            y = [Q(k, data["scale"]) for k in c["knots"][-1][0]]
            return y[:d], y[d:-7], y[-7:-2]

        q, v, heat = states(fine)
        _, w, _ = states(coarse)
        self.assertEqual(len(w), 7)
        self.assertIn(f"⟪u,y.2.1⟫ = {fine['knots'][-1][0][23]} / {data['scale']}", lean)
        self.assertGreater(v[7] - Q(fine["state"], data["ticks"]), Q(869, 10**9))
        for i, z in enumerate(heat):
            key = "y.2.2.2.1" if i == 4 else f"y.2.2.1 {i}"
            numerator = fine["heats"][i]
            self.assertEqual(z, Q(numerator, data["scale"]))
            self.assertIn(f"{key} = {numerator} / {data['scale']}", lean)

        def slope(a):
            return sum(x * (-1) ** i / factorial(i) for i, x in enumerate(a[1:]))

        bend = sum(2 * q[i] * Q(3, 4) ** i / factorial(i) for i in range(2, len(q), 2))
        for r in (slope(v), slope(w), bend):
            self.assertIn(f"{r.numerator} / {r.denominator}", lean)
        margin = Q(fine["labels"], data["ticks"])
        self.assertEqual(margin, Q(267, 10**12))
        self.assertGreater(slope(v) - slope(w) - margin, Q(903, 10**12))
        self.assertLess(bend + 4 * margin, Q(-43519, 10**7))


if __name__ == "__main__":
    unittest.main()
