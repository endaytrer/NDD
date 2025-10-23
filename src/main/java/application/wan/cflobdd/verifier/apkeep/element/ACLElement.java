package application.wan.cflobdd.verifier.apkeep.element;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.Iterator;
import java.util.LinkedList;

import application.wan.cflobdd.verifier.apkeep.core.BDDRuleItem;
import application.wan.cflobdd.verifier.apkeep.core.ChangeItem;
import application.wan.cflobdd.verifier.common.ACLRule;

import application.wan.cflobdd.verifier.common.BDDACLWrapper;

import org.ants.cflobdd.CFLOBDD;

public class ACLElement extends Element {

	LinkedList<BDDRuleItem<ACLRule>> acl_rule;

	public ACLElement(String ename) {
		super(ename);
		acl_rule = new LinkedList<BDDRuleItem<ACLRule>>();
	}

	public void Initialize() {
		// initialize the rule list with a default deny rule
		ACLRule rule = new ACLRule();
		rule.permitDeny = "deny";
		rule.priority = -1;
		BDDRuleItem<ACLRule> new_rule = new BDDRuleItem<ACLRule>(rule, BDDACLWrapper.bddTrue.clone(), BDDACLWrapper.bddTrue.clone());
		acl_rule.add(new_rule);

		// initialize the AP set for port deny
		String deny_port = "deny";
		HashSet<CFLOBDD> alltrue = new HashSet<CFLOBDD>();
		alltrue.addAll(apc.AP);
		port_aps_raw.put(deny_port, alltrue);

		// initialize the AP set for port permit
		String permit_port = "permit";
		HashSet<CFLOBDD> allfalse = new HashSet<CFLOBDD>();
		port_aps_raw.put(permit_port, allfalse);
	}

	public ArrayList<ChangeItem> InsertACLRule(ACLRule rule) {

		ArrayList<ChangeItem> changeset = new ArrayList<ChangeItem>();

		CFLOBDD rule_bdd = bdd.ConvertACLRule(rule);
		int priority = rule.getPriority();
		CFLOBDD residual = rule_bdd.clone();
		CFLOBDD residual2 = BDDACLWrapper.bddFalse.clone();
		int cur_position = 0;
		boolean inserted = false;

		BDDRuleItem<ACLRule> default_item = acl_rule.getLast();

		Iterator<BDDRuleItem<ACLRule>> it = acl_rule.iterator();
		while (it.hasNext() && !residual.equals(BDDACLWrapper.bddFalse)) {
			BDDRuleItem<ACLRule> item = it.next();
			// TODO: fast check whether the rule is not affected by any rule
			if (item.rule.getPriority() >= priority) {
				if (!residual.equals(BDDACLWrapper.bddFalse)
						&& !CFLOBDD.and(residual, item.rule_bdd).equals(BDDACLWrapper.bddFalse)) {
					residual = bdd.diffto(residual, item.rule_bdd);
				}
				cur_position++;
			} else {
				if (!inserted) {
					// fast check whether the default rule is the only rule affected
					CFLOBDD temp = bdd.diff(residual, default_item.matches);
					if (temp.equals(BDDACLWrapper.bddFalse)) {
						default_item.matches = bdd.diffto(default_item.matches, residual);
						if (!default_item.rule.permitDeny.equals(rule.get_type())) {
							ChangeItem change_item = new ChangeItem(default_item.rule.permitDeny, rule.get_type(),
									residual);
							changeset.add(change_item);
						}
						break;
					}

					temp.deref();
					residual2 = residual.clone();
					inserted = true;
				}

				if (residual2.equals(BDDACLWrapper.bddFalse)) {
					break;
				}

				CFLOBDD delta = CFLOBDD.and(item.matches, residual2);
				if (!delta.equals(BDDACLWrapper.bddFalse)) {
					item.matches = bdd.diffto(item.matches, delta);
					residual2 = bdd.diffto(residual2, delta);

					String foward_port = item.rule.get_type();

					if (!foward_port.equals(rule.get_type())) {
						ChangeItem change_item = new ChangeItem(foward_port, rule.get_type(), delta);
						changeset.add(change_item);
					}
				}
			}
		}

		// add the new rule into the installed forwarding rule list
		BDDRuleItem<ACLRule> new_rule = new BDDRuleItem<ACLRule>(rule, rule_bdd);
		new_rule.matches = residual;
		acl_rule.add(cur_position, new_rule);

		// check whether the forwarding port exists, if not create it,
		// and initialize the AP set of the port to empty
		String iname = rule.get_type();
		if (!port_aps_raw.containsKey(iname)) {
			HashSet<CFLOBDD> aps_raw = new HashSet<CFLOBDD>();
			port_aps_raw.put(iname, aps_raw);
		}

		if (!residual2.equals(BDDACLWrapper.bddFalse)) {
			residual2.deref();
		}

		return changeset;
	}

	public ArrayList<ChangeItem> RemoveACLRule(ACLRule rule) {
		ArrayList<ChangeItem> changeset = new ArrayList<ChangeItem>();
		Iterator<BDDRuleItem<ACLRule>> it = acl_rule.iterator();
		BDDRuleItem<ACLRule> delete_item = null;
		int remove_position = 0;
		boolean isFound = false;
		while (it.hasNext()) {
			delete_item = it.next();
			if (delete_item.rule.equals(rule)) {
				isFound = true;
				break;
			}
			remove_position++;
		}
		if (!isFound) {
			System.err.println("Rule not found: " + rule);
			System.exit(0);
			return changeset;
		}

		CFLOBDD residual = delete_item.matches.clone();
		while (it.hasNext() && !residual.equals(BDDACLWrapper.bddFalse)) {
			BDDRuleItem<ACLRule> item = it.next();
			CFLOBDD delta = CFLOBDD.and(residual, item.rule_bdd);
			if (!delta.equals(BDDACLWrapper.bddFalse)) {
				item.matches.orWith(delta);
				residual = bdd.diffto(residual, delta);
				String foward_port = item.rule.get_type();
				if (!foward_port.equals(rule.get_type())) {
					ChangeItem change_item = new ChangeItem(rule.get_type(), foward_port, delta);
					changeset.add(change_item);
				}
			}
		}

		delete_item.matches.deref();
		delete_item.rule_bdd.deref();
		acl_rule.remove(remove_position);

		return changeset;
	}

	public HashSet<String> getAPPorts(CFLOBDD ap) {
		HashSet<String> ports = new HashSet<String>();
		for (String port : port_aps_raw.keySet()) {
			if (port_aps_raw.get(port).contains(ap)) {
				ports.add(port);
			}
		}
		return ports;
	}

	// new added
	public String getAPPort(CFLOBDD ap) {
		// TODO Auto-generated method stub
		for (String port : port_aps_raw.keySet()) {
			if (port_aps_raw.get(port).contains(ap)) {
				return port;
			}
		}
		return "deny";
	}
}
