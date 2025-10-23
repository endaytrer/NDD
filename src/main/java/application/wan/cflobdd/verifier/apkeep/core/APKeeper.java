package application.wan.cflobdd.verifier.apkeep.core;

import java.util.*;

import application.wan.cflobdd.verifier.apkeep.checker.Property;
import application.wan.cflobdd.verifier.apkeep.element.ACLElement;
import application.wan.cflobdd.verifier.apkeep.element.Element;
import application.wan.cflobdd.verifier.apkeep.element.NATElement;
import application.wan.cflobdd.verifier.apkeep.utils.Parameters;
import application.wan.cflobdd.verifier.apkeep.utils.UtilityTools;
import application.wan.cflobdd.verifier.common.BDDACLWrapper;
import application.wan.cflobdd.verifier.common.PositionTuple;

// import jdd.bdd.BDD;
import org.ants.cflobdd.CFLOBDD;

/**
 * Computes Atomic Predicates using BDDs.
 */
public class APKeeper {

	public static boolean MergeAP = false;
	static boolean UpdateReachability = false;
	boolean is_FW;

	static BDDACLWrapper bddengine;
	public HashSet<CFLOBDD> AP;

	HashMap<String, Element> elements;

	HashMap<CFLOBDD, HashSet<PositionTuple>> AP_EDGE_REF;
	HashMap<String, CFLOBDD> PrefixBDDMap;

	// predicateBDD -> count
	HashMap<Integer, Integer> PredicateBDD;
	// aclbdd -> {apbdd1, apbdd2, ...}
	HashMap<Integer, HashSet<Integer>> PredicateREP;

	public HashSet<String> nat_names;

	public HashMap<CFLOBDD, HashMap<String, HashSet<String>>> ap_ports;
	HashMap<HashMap<String, HashSet<String>>, HashSet<CFLOBDD>> ports_aps;
	HashSet<HashMap<String, HashSet<String>>> ports_to_merge;

	long success_merge_time = 0;
	long fail_merge_time = 0;
	public int mergeable_aps = 0;

	public APKeeper(BDDACLWrapper bddengine, boolean is_FW) {
		this.is_FW = is_FW;
		if (Parameters.PROPERTIES_TO_CHECK.contains(Property.Reachability)) {
			UpdateReachability = true;
		}
		APKeeper.bddengine = bddengine;
		AP = new HashSet<CFLOBDD>();
		elements = new HashMap<String, Element>();
		AP_EDGE_REF = new HashMap<CFLOBDD, HashSet<PositionTuple>>();
		PrefixBDDMap = new HashMap<String, CFLOBDD>();

		nat_names = new HashSet<String>();

		ap_ports = new HashMap<CFLOBDD, HashMap<String, HashSet<String>>>();
		ports_aps = new HashMap<HashMap<String, HashSet<String>>, HashSet<CFLOBDD>>();

		ports_to_merge = new HashSet<HashMap<String, HashSet<String>>>();

		PredicateBDD = new HashMap<Integer, Integer>();
		PredicateREP = new HashMap<Integer, HashSet<Integer>>();
	}

	public void Initialize() {
		HashSet<CFLOBDD> aps = new HashSet<CFLOBDD>();
		HashMap<String, HashSet<String>> ports = new HashMap<String, HashSet<String>>();

		for (Element e : elements.values()) {
			String name = e.name;
			HashSet<String> port = new HashSet<String>();

			if (e instanceof ACLElement) {
				port.add("deny");
			} else {
				port.add("default");
			}
			ports.put(name, port);
		}
		AP.add(BDDACLWrapper.bddTrue.clone());
		ap_ports.put(BDDACLWrapper.bddTrue.clone(), ports);
		aps.add(BDDACLWrapper.bddTrue.clone());
		ports_aps.put(ports, aps);
	}

	public void AddElement(String dname, Element e) {
		elements.put(dname, e);
	}

	public CFLOBDD GetPrefixBDD(long destip, int prefixlen) {
		String prefix = destip + " " + prefixlen;
		CFLOBDD prefixbdd = BDDACLWrapper.bddFalse.clone();
		if (PrefixBDDMap.containsKey(prefix)) {
			prefixbdd = PrefixBDDMap.get(prefix).clone();
		} else {
			prefixbdd = bddengine.encodeDstIPPrefix(destip, prefixlen);
			PrefixBDDMap.put(prefix, prefixbdd);
		}
		return prefixbdd;
	}

	public void RemovePrefixBDD(long destip, int prefixlen) {
		String prefix = destip + " " + prefixlen;
		if (PrefixBDDMap.containsKey(prefix)) {
			PrefixBDDMap.remove(prefix);
		}
	}

	public void UpdateSplitAP(CFLOBDD origin, CFLOBDD parta, CFLOBDD partb) {
		if (!AP.contains(origin)) {
			System.out.println("Error: origin AP " + origin + " not found");
			System.exit(1);
		}

		AP.remove(origin);
		AP.add(parta.clone());
		AP.add(partb.clone());

		if (ap_ports.containsKey(origin)) {
			HashMap<String, HashSet<String>> ports_a = ap_ports.get(origin);
			ap_ports.put(parta, ports_a);
			HashMap<String, HashSet<String>> ports_b = new HashMap<String, HashSet<String>>();
			for (String str : ports_a.keySet()) {
				ports_b.put(str, new HashSet<String>(ports_a.get(str)));
			}
			ap_ports.put(partb, ports_b);

			// update each element's AP set
			for (String elementname : elements.keySet()) {
				if (elements.get(elementname) instanceof NATElement) {
					elements.get(elementname).UpdateAPSetSplit(origin, parta, partb, !is_FW);
				} else {
					elements.get(elementname).UpdateAPSetSplit(origin, parta, partb, true);
				}
			}

			ap_ports.remove(origin);

			if (MergeAP) {
				ports_aps.get(ports_a).remove(origin);
				ports_aps.get(ports_a).add(parta.clone());
				ports_aps.get(ports_a).add(partb.clone());
				mergeable_aps++;
			}
		}

		origin.deref();
	}

	public void UpdateTransferAP(PositionTuple pt1, PositionTuple pt2, CFLOBDD ap) {
		if (!ap_ports.containsKey(ap)) {
			System.out.println(AP);
			System.out.println(ap_ports);
			System.err.println("Error: AP edge reference not found {UpdateTransferAP(PositionTuple pt1, PositionTuple pt2, CFLOBDD ap)}" + ap);
		}

		HashMap<String, HashSet<String>> ports = ap_ports.get(ap);

		if (!MergeAP) {
			HashSet<String> e_ports = ports.get(pt2.getDeviceName());
			if (e_ports == null) {
				e_ports = new HashSet<String>();
			}
			e_ports.remove(pt1.getPortName());
			e_ports.add(pt2.getPortName());
			ports.put(pt2.getDeviceName(), e_ports);
		} else {
			HashSet<CFLOBDD> aps = ports_aps.get(ports);
			aps.remove(ap);

			// the ap set becomes empty, then remove the ports entry
			if (aps.isEmpty()) {
				ports_aps.remove(ports);
			}
			// the ap set is non-empty, then clone the ports
			else {
				mergeable_aps--;

				// the ap set has one ap, then do not merge it
				if (aps.size() == 1) {
					ports_to_merge.remove(ports);
				}

				HashMap<String, HashSet<String>> new_ports = new HashMap<String, HashSet<String>>();
				for (String e_name : ports.keySet()) {
					new_ports.put(e_name, new HashSet<String>(ports.get(e_name)));
				}
				ports = new_ports;
			}

			HashSet<String> e_ports = ports.get(pt2.getDeviceName());
			if (e_ports == null) {
				e_ports = new HashSet<String>();
			}
			e_ports.remove(pt1.getPortName());
			e_ports.add(pt2.getPortName());
			ports.put(pt2.getDeviceName(), e_ports);
			ap_ports.put(ap, ports);

			if (!ports_aps.containsKey(ports)) {
				ports_aps.put(ports, new HashSet<CFLOBDD>());
			}
			aps = ports_aps.get(ports);
			if (!aps.isEmpty()) {
				mergeable_aps++;
			}
			aps.add(ap);
			if (aps.size() == 2) {
				ports_to_merge.add(ports);
			}
		}
	}

	public void UpdateTransferAPBatch(CFLOBDD ap, HashMap<String, HashSet<String>> remove_pts,
			HashMap<String, HashSet<String>> add_pts) {
		if (!ap_ports.containsKey(ap)) {
			System.out.println(AP);
			System.out.println(ap_ports);
			System.err.println("Error: AP edge reference not found {UpdateTransferAPBatch(CFLOBDD ap, HashMap<String, HashSet<String>> remove_pts, HashMap<String, HashSet<String>> add_pts)}" + ap);
		}

		HashMap<String, HashSet<String>> ports = ap_ports.get(ap);
		if (!MergeAP) {
			for (String device : remove_pts.keySet()) {
				HashSet<String> e_ports = ports.get(device);
				if (e_ports == null) {
					e_ports = new HashSet<String>();
				}
				e_ports.removeAll(remove_pts.get(device));
				ports.put(device, e_ports);
				if (add_pts.containsKey(device)) {
					e_ports.addAll(add_pts.get(device));
				}
			}
			for (String device : add_pts.keySet()) {
				if (remove_pts.containsKey(device))
					continue;
				HashSet<String> e_ports = ports.get(device);
				if (e_ports == null) {
					e_ports = new HashSet<String>();
				}
				e_ports.addAll(add_pts.get(device));
				ports.put(device, e_ports);
			}
		} else {
			HashSet<CFLOBDD> aps = ports_aps.get(ports);
			aps.remove(ap);

			// the ap set becomes empty, then remove the ports entry
			if (aps.isEmpty()) {
				ports_aps.remove(ports);
			}
			// the ap set is non-empty, then clone the ports
			else {
				mergeable_aps--;
				// the ap set has one ap, then do not merge it
				if (aps.size() == 1) {
					ports_to_merge.remove(ports);
				}
				HashMap<String, HashSet<String>> new_ports = new HashMap<String, HashSet<String>>();
				for (String e_name : ports.keySet()) {
					new_ports.put(e_name, new HashSet<String>(ports.get(e_name)));
				}
				ports = new_ports;
			}

			for (String device : remove_pts.keySet()) {
				HashSet<String> e_ports = ports.get(device);
				if (e_ports == null) {
					e_ports = new HashSet<String>();
				}
				e_ports.removeAll(remove_pts.get(device));
				ports.put(device, e_ports);
				if (add_pts.containsKey(device)) {
					e_ports.addAll(add_pts.get(device));
				}
			}
			for (String device : add_pts.keySet()) {
				if (remove_pts.containsKey(device))
					continue;
				HashSet<String> e_ports = ports.get(device);
				if (e_ports == null) {
					e_ports = new HashSet<String>();
				}
				e_ports.addAll(add_pts.get(device));
				ports.put(device, e_ports);
			}

			ap_ports.put(ap, ports);

			if (!ports_aps.containsKey(ports)) {
				ports_aps.put(ports, new HashSet<CFLOBDD>());
			}
			aps = ports_aps.get(ports);
			if (!aps.isEmpty()) {
				mergeable_aps++;
			}
			aps.add(ap);
			if (aps.size() == 2) {
				ports_to_merge.add(ports);
			}
		}
	}

	public void UpdateCopyAP(PositionTuple pt1, PositionTuple pt2, CFLOBDD ap) {
		if (!ap_ports.containsKey(ap)) {
			System.out.println(AP);
			System.out.println(ap_ports);
			System.err.println("Error: AP edge reference not found {UpdateCopyAP(PositionTuple pt1, PositionTuple pt2, CFLOBDD ap)}" + ap);
		}

		HashMap<String, HashSet<String>> ports = ap_ports.get(ap);

		if (!MergeAP) {
			HashSet<String> e_ports = ports.get(pt2.getDeviceName());
			if (e_ports == null) {
				e_ports = new HashSet<String>();
			}
			e_ports.add(pt2.getPortName());
			ports.put(pt2.getDeviceName(), e_ports);
		} else {
			HashSet<CFLOBDD> aps = ports_aps.get(ports);
			aps.remove(ap);

			// the ap set becomes empty, then remove the ports entry
			if (aps.isEmpty()) {
				ports_aps.remove(ports);
			}
			// the ap set is non-empty, then clone the ports
			else {
				mergeable_aps--;

				// the ap set has one ap, then do not merge it
				if (aps.size() == 1) {
					ports_to_merge.remove(ports);
				}

				HashMap<String, HashSet<String>> new_ports = new HashMap<String, HashSet<String>>();
				for (String e_name : ports.keySet()) {
					new_ports.put(e_name, new HashSet<String>(ports.get(e_name)));
				}
				ports = new_ports;
			}

			HashSet<String> e_ports = ports.get(pt2.getDeviceName());
			if (e_ports == null) {
				e_ports = new HashSet<String>();
			}
			e_ports.add(pt2.getPortName());
			ports.put(pt2.getDeviceName(), e_ports);
			ap_ports.put(ap, ports);

			if (!ports_aps.containsKey(ports)) {
				ports_aps.put(ports, new HashSet<CFLOBDD>());
			}
			aps = ports_aps.get(ports);
			if (!aps.isEmpty()) {
				mergeable_aps++;
			}
			aps.add(ap);
			if (aps.size() == 2) {
				ports_to_merge.add(ports);
			}
		}
	}

	public void TryMergeAPBatch(HashMap<String, HashSet<CFLOBDD>> moved_batch_aps) {
		if (!MergeAP)
			return;
		if (ports_to_merge.isEmpty())
			return;

		for (HashMap<String, HashSet<String>> ports : new ArrayList<>(ports_to_merge)) {
			HashSet<CFLOBDD> aps = ports_aps.get(ports);
			CFLOBDD merged_ap = bddengine.OrInBatch(UtilityTools.HashSetToArray(aps));
			mergeable_aps = mergeable_aps - aps.size() + 1;

			for (String key : moved_batch_aps.keySet()) {
				if (moved_batch_aps.get(key).removeAll(aps)) {
					moved_batch_aps.get(key).add(merged_ap);
				}
			}
			UpdateMergeAPBatch(merged_ap, aps);
			ports_to_merge.remove(ports);
		}
	}

	public void TryMergeAPBatchNAT() {
		if (ports_to_merge.isEmpty())
			return;

		for (HashMap<String, HashSet<String>> ports : new ArrayList<>(ports_to_merge)) {
			HashSet<CFLOBDD> aps = ports_aps.get(ports);
			if (aps == null) {
				System.out.println(ports);
				for (HashMap<String, HashSet<String>> port : ports_aps.keySet()) {
					System.out.println(port);
					System.out.println(ports_aps.get(port));
				}
			}
			if (!CheckRWMergable(aps)) {
				continue;
			}
			CFLOBDD merged_ap = bddengine.OrInBatch(aps);
			mergeable_aps = mergeable_aps - aps.size() + 1;
			UpdateMergeAPBatch(merged_ap, aps);
			ports_to_merge.remove(ports);
		}
	}

	// public void TryMergeAPBatchNAT(HashMap<String, HashSet<Integer>>
	// moved_batch_aps) {
	// if (!MergeAP)
	// return;
	// if (ports_to_merge.isEmpty())
	// return;

	// boolean remain = false;
	// while(!remain)
	// {
	// int pa = 0;
	// int pb = 0;
	// remain = true;
	// for (HashMap<String, HashSet<String>> ports : new
	// ArrayList<>(ports_to_merge))
	// {
	// HashSet<Integer> aps = ports_aps.get(ports);
	// HashSet<Integer> aps1 =new HashSet<>(aps);
	// for(int ap : aps)
	// {
	// for(int another_ap : aps1)
	// {
	// if(another_ap == ap)continue;
	// if(!CheckRWMergable(ap, another_ap))continue;
	// remain = false;
	// pa = ap;
	// pb = another_ap;
	// break;
	// }
	// if(!remain)break;
	// }
	// if(!remain)break;
	// }
	// if(!remain)
	// {
	// int merged_ap = bddengine.getBDD().ref(bddengine.getBDD().or(pa, pb));
	// UpdateMergeAP(pa, pb, merged_ap);
	// }
	// }
	// }

	public void UpdateMergeAPBatch(CFLOBDD merged_ap, HashSet<CFLOBDD> aps) {
		if (!AP.containsAll(aps)) {
			System.out.println(AP);
			System.err.println("Error: origin APs " + aps + " not found");
			System.exit(1);
		}

		AP.removeAll(aps);
		AP.add(merged_ap);

		// for(int ap : ap_ports.keySet())
		// {
		// for(String device : ap_ports.get(ap).keySet())
		// {
		// if(!device.equals("config1591_EHLL6k1ps7neHAAHnw4Eh"))continue;
		// System.out.print(ap+" "+device);
		// for(String port : ap_ports.get(ap).get(device))
		// {
		// System.out.print(" "+port);
		// }
		// System.out.println();
		// }
		// }
		HashMap<String, HashSet<String>> ports = ap_ports.get(aps.toArray()[0]);
		for (String elementname : elements.keySet()) {
			HashSet<String> e_ports = ports.get(elementname);
			if (e_ports == null) {
				if (elements.get(elementname) instanceof ACLElement) {
					ACLElement acle = (ACLElement) elements.get(elementname);
					e_ports = acle.getAPPorts((CFLOBDD) aps.toArray()[0]);
				} else {
					e_ports = new HashSet<String>();
					e_ports.add("default");
				}
			}
			if (elements.get(elementname) instanceof NATElement) {
				elements.get(elementname).UpdateAPSetMergeBatch(e_ports, merged_ap, aps, !is_FW);
			} else {
				elements.get(elementname).UpdateAPSetMergeBatch(e_ports, merged_ap, aps, true);
			}
		}
		ap_ports.put(merged_ap, ports);
		for (CFLOBDD ap : aps) {
			ap.deref();
			ap_ports.remove(ap);
		}

		aps.clear();
		aps.add(merged_ap);
	}

	// public void CheckCorrectness() {
	// int sum = BDDACLWrapper.BDDFalse;
	// for (int ap1 : AP) {
	// int intersect = bddengine.getBDD().ref(bddengine.getBDD().and(sum, ap1));
	// if (intersect != BDDACLWrapper.BDDFalse) {
	// System.err.println("Some APs overlap");
	// bddengine.getBDD().deref(intersect);
	// System.exit(0);
	// }
	// sum = bddengine.getBDD().orTo(sum, ap1);
	// for (int ap2 : AP) {
	// if (ap1 != ap2 && AP_EDGE_REF.get(ap1).equals(AP_EDGE_REF.get(ap2))) {
	// System.err.println("APs are not merged correctly");
	// System.exit(0);
	// }
	// }
	// }
	// if (sum != BDDACLWrapper.BDDTrue) {
	// System.err.println("APs do not sum to true");
	// System.exit(0);
	// }
	// }

	public long getAPNum() {
		return AP.size();
	}

	public HashSet<String> getAPPrefixes(HashSet<CFLOBDD> aps) {
		HashSet<String> ip_prefixs = new HashSet<String>();
		int[] dstip = new int[32];

		for (CFLOBDD ap_origin : aps) {
			CFLOBDD ap = ap_origin.clone();
			while (!ap.equals(BDDACLWrapper.bddFalse)) {
				int[] header = ap.oneSat();
				int offset = 32;
				int prefix_len = 32;
				for (int i = 0; i < 32; i++) {
					if (header[offset + i] == -1) {
						dstip[i] = 0;
						prefix_len--;
					} else {
						dstip[i] = header[offset + i];
					}
				}
				String ip_prefix = UtilityTools.IpBinToString(dstip);
				long ip_prefix_long = UtilityTools.IPStringToLong(ip_prefix);
				ip_prefixs.add(ip_prefix + "/" + prefix_len);
				CFLOBDD prefix_bdd = bddengine.encodeDstIPPrefix(ip_prefix_long, prefix_len);
				ap = bddengine.diff(ap, prefix_bdd);
			}
		}
		return ip_prefixs;
	}

	// new added
	public void AddAllTrueAP(PositionTuple pt) {
		if (AP.add(BDDACLWrapper.bddTrue.clone())) {
			AP_EDGE_REF.put(BDDACLWrapper.bddTrue.clone(), new HashSet<PositionTuple>());
		}
		AP_EDGE_REF.get(BDDACLWrapper.bddTrue).add(pt);
	}

	public CFLOBDD TryMergeAP(CFLOBDD ap) {

		if (!MergeAP)
			return ap;
		HashMap<String, HashSet<String>> ports = ap_ports.get(ap);
		HashSet<CFLOBDD> aps = ports_aps.get(ports);
		if (aps.size() > 1) {
			for (CFLOBDD one_ap : aps) {
				if (one_ap.equals(ap))
					continue;
				if (!CheckRWMergable(one_ap, ap))
					continue;
				CFLOBDD merged_ap = CFLOBDD.or(ap, one_ap);
				UpdateMergeAP(one_ap, ap, merged_ap);
				return merged_ap;
			}
		}
		return ap;
	}

	public boolean CheckRWMergable(CFLOBDD ap1, CFLOBDD ap2) {
		if (nat_names.isEmpty())
			return true;
		for (String nat_name : nat_names) {
			NATElement nat = (NATElement) elements.get(nat_name);
			if (!nat.IsMergable(ap1, ap2, !is_FW))
				return false;
		}
		return true;
	}

	public boolean CheckRWMergable(HashSet<CFLOBDD> aps) {
		if (nat_names.isEmpty())
			return true;
		for (String nat_name : nat_names) {
			NATElement nat = (NATElement) elements.get(nat_name);
			if (!nat.IsMergable(aps, !is_FW))
				return false;
		}
		return true;
	}

	public void UpdateMergeAP(CFLOBDD ap1, CFLOBDD ap2, CFLOBDD merged_ap) {
		if (!AP.contains(ap1) || !AP.contains(ap2)) {
			System.out.println(AP);
			System.err.println("Error: origin AP " + ap1 + " or " + ap2 + " not found");
			System.exit(1);
		}

		AP.remove(ap1);
		AP.remove(ap2);
		AP.add(merged_ap);

		HashMap<String, HashSet<String>> ports = ap_ports.get(ap1);
		for (String elementname : elements.keySet()) {
			for (String port : ports.get(elementname)) {
				if (port == null) {
					if (elements.get(elementname) instanceof ACLElement) {
						ACLElement acle = (ACLElement) elements.get(elementname);
						port = acle.getAPPort(ap1);
					} else {
						port = "default";
					}
				}
				if (elements.get(elementname) instanceof NATElement) {
					elements.get(elementname).UpdateAPSetMerge(port, merged_ap, ap1, ap2, !is_FW);
				} else {
					elements.get(elementname).UpdateAPSetMerge(port, merged_ap, ap1, ap2, true);
				}
			}
		}
		ap_ports.put(merged_ap, ports);
		ap_ports.remove(ap1);
		ap_ports.remove(ap2);

		HashSet<CFLOBDD> aps = ports_aps.get(ports);
		aps.remove(ap1);
		aps.remove(ap2);
		aps.add(merged_ap);

		ap1.deref();
		ap2.deref();
	}

	public boolean HasAP(CFLOBDD ap) {
		return AP.contains(ap);
	}

	public void AddPredicate(CFLOBDD pred) {
		CFLOBDD predneg = CFLOBDD.not(pred);

		HashSet<CFLOBDD> oldList = new HashSet<CFLOBDD>(AP);

		for (CFLOBDD oldap : oldList) {
			// System.out.print("pred:");
			// bddengine.getBDD().printNode(pred);
			// System.out.print("oldap:");
			// bddengine.getBDD().printNode(oldap);
			CFLOBDD parta = CFLOBDD.and(pred, oldap);
			// System.out.print("parta:");
			// bddengine.getBDD().printNode(parta);
			if (!parta.equals(BDDACLWrapper.bddFalse)) {
				CFLOBDD partb = CFLOBDD.and(predneg, oldap);
				if (!partb.equals(BDDACLWrapper.bddFalse)) {
					UpdateSplitAP(oldap, parta, partb);
				}
			}
		}
	}

	public HashSet<CFLOBDD> getAPExp(CFLOBDD PredicateBDD) {
		HashSet<CFLOBDD> apexp = new HashSet<CFLOBDD>();
		// get the expression
		if (PredicateBDD.equals(BDDACLWrapper.bddFalse)) {
			return apexp;
		} else if (PredicateBDD.equals(BDDACLWrapper.bddTrue)) {
			return new HashSet<CFLOBDD>(AP);
		}

		for (CFLOBDD oneap : AP) {
			if (!CFLOBDD.and(oneap, PredicateBDD).equals(BDDACLWrapper.bddFalse)) {
				apexp.add(oneap.clone());
			}
		}
		return apexp;
	}
}
