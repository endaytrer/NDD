package application.wan.cflobdd.verifier.apkeep.checker;

import java.io.FileWriter;
import java.io.IOException;
import java.io.PrintWriter;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Stack;

import org.ants.cflobdd.CFLOBDD;

import application.wan.cflobdd.verifier.common.BDDACLWrapper;
import application.wan.cflobdd.exp.EvalDataplaneVerifier;
import application.wan.cflobdd.verifier.apkeep.core.Network;

import application.wan.cflobdd.verifier.apkeep.element.ACLElement;
import application.wan.cflobdd.verifier.apkeep.element.ForwardElement;
import application.wan.cflobdd.verifier.common.PositionTuple;

public class Checker {
    Network net;
    Stack<TranverseNode> queue;
    public HashSet<String> ans;
    HashMap<PositionTuple, HashMap<PositionTuple, CFLOBDD>> reach;

    public Checker(Network net) {
        this.net = net;
        queue = new Stack<TranverseNode>();
        ans = new HashSet<>();
        reach = new HashMap<PositionTuple, HashMap<PositionTuple, CFLOBDD>>();
        for (String device : net.edge_ports.keySet()) {
            for (String port : net.edge_ports.get(device)) {
                HashMap<PositionTuple, CFLOBDD> subMap = new HashMap<PositionTuple, CFLOBDD>();
                subMap.put(new PositionTuple(device, port), BDDACLWrapper.bddTrue.clone());
                reach.put(new PositionTuple(device, port), subMap);
                HashSet<CFLOBDD> all_fw = new HashSet<CFLOBDD>(net.apk.AP);
                HashSet<CFLOBDD> all_acl = new HashSet<CFLOBDD>(net.ACL_apk.AP);
                queue.add(new TranverseNode(new PositionTuple(device, port), all_fw, all_acl));
            }
        }
    }

    public void PropertyCheck() throws IOException {
        while (!queue.isEmpty()) {
            // System.out.println(net.bdd_engine.getBDD().table_size);
            TranverseNode curr_node = queue.pop();
            if (curr_node.curr.getDeviceName().split("_").length == 1) // forward element
            {
                ForwardElement curr_device = net.FWelements.get(curr_node.curr.getDeviceName());
                for (String out_port : curr_device.port_aps_raw.keySet()) {
                    if (out_port.equalsIgnoreCase("default") || out_port.equalsIgnoreCase(curr_node.curr.getPortName()))
                        continue;

                    HashSet<CFLOBDD> next_fw_aps = new HashSet<CFLOBDD>(curr_node.fw_aps);
                    next_fw_aps.retainAll(curr_device.port_aps_raw.get(out_port));

                    if (next_fw_aps.size() == 0)
                        continue;
                    if (net.edge_ports.containsKey(curr_node.curr.getDeviceName())
                            && net.edge_ports.get(curr_node.curr.getDeviceName()).contains(out_port)) {
                        CFLOBDD reachPackets = mergeSet(next_fw_aps, curr_node.acl_aps);
                        if (!reachPackets.equals(BDDACLWrapper.bddFalse)) {
                            if (!ans.contains(
                                    curr_node.source.getDeviceName() + "->" + curr_node.curr.getDeviceName())) {
                                ans.add(curr_node.source.getDeviceName() + "->" + curr_node.curr.getDeviceName());
                            }
                        }
                        if (EvalDataplaneVerifier.CHECK_CORRECTNESS) {
                            if (!reach.containsKey(curr_node.source)) {
                                reach.put(curr_node.source, new HashMap<PositionTuple, CFLOBDD>());
                            }
                            CFLOBDD origin;
                            if (reach.get(curr_node.source)
                                    .containsKey(new PositionTuple(curr_node.curr.getDeviceName(), out_port))) {
                                origin = reach.get(curr_node.source)
                                        .get(new PositionTuple(curr_node.curr.getDeviceName(), out_port));
                            } else {
                                origin = BDDACLWrapper.bddFalse.clone();
                            }
                            CFLOBDD reach_bdd = CFLOBDD.or(origin, reachPackets);
                            origin.deref();
                            if (!reach_bdd.equals(BDDACLWrapper.bddFalse)) {
                                reach.get(curr_node.source).put(
                                        new PositionTuple(curr_node.curr.getDeviceName(), out_port),
                                        reach_bdd);
                            }
                        }
                        reachPackets.deref();
                        continue;
                    }
                    for (PositionTuple next_pt : net.topology.get(new PositionTuple(curr_device.name, out_port))) {
                        if (curr_node.visited.contains(next_pt.getDeviceName())) {
                            if (!mergeSet(next_fw_aps, curr_node.acl_aps).equals(BDDACLWrapper.bddFalse)) {
                            }
                            continue;
                        }
                        queue.push(new TranverseNode(curr_node.source, next_pt, next_fw_aps, curr_node.acl_aps,
                                curr_node.visited));
                    }
                }
            } else // acl element
            {
                ACLElement curr_device = net.ACLelements_application.get(curr_node.curr.getDeviceName());
                for (String out_port : curr_device.port_aps_raw.keySet()) {
                    if (out_port.equalsIgnoreCase("deny") || out_port.equalsIgnoreCase(curr_node.curr.getPortName()))
                        continue;

                    HashSet<CFLOBDD> next_acl_aps = new HashSet<CFLOBDD>(curr_node.acl_aps);
                    next_acl_aps.retainAll(curr_device.port_aps_raw.get(out_port));

                    if (next_acl_aps.size() == 0)
                        continue;
                    if (net.edge_ports.containsKey(curr_node.curr.getDeviceName())
                            && net.edge_ports.get(curr_node.curr.getDeviceName()).contains(out_port)) {
                        CFLOBDD reachPackets = mergeSet(curr_node.fw_aps, next_acl_aps);
                        if (!reachPackets.equals(BDDACLWrapper.bddFalse)) {
                            if (!ans.contains(
                                    curr_node.source.getDeviceName() + "->" + curr_node.curr.getDeviceName())) {
                                ans.add(curr_node.source.getDeviceName() + "->" + curr_node.curr.getDeviceName());
                            }
                        }
                        if (EvalDataplaneVerifier.CHECK_CORRECTNESS) {
                            if (!reach.containsKey(curr_node.source)) {
                                reach.put(curr_node.source, new HashMap<PositionTuple, CFLOBDD>());
                            }
                            CFLOBDD origin;
                            if (reach.get(curr_node.source)
                                    .containsKey(new PositionTuple(curr_node.curr.getDeviceName(), out_port))) {
                                origin = reach.get(curr_node.source)
                                        .get(new PositionTuple(curr_node.curr.getDeviceName(), out_port));
                            } else {
                                origin = BDDACLWrapper.bddFalse.clone();
                            }
                            CFLOBDD reach_bdd = CFLOBDD.or(origin, reachPackets);
                            origin.deref();
                            if (!reach_bdd.equals(BDDACLWrapper.bddFalse)) {
                                reach.get(curr_node.source).put(
                                        new PositionTuple(curr_node.curr.getDeviceName(), out_port),
                                        reach_bdd);
                            }
                        }
                        reachPackets.deref();
                        continue;
                    }
                    for (PositionTuple next_pt : net.topology.get(new PositionTuple(curr_device.name, out_port))) {
                        if (curr_node.visited.contains(next_pt.getDeviceName())) {
                            if (!mergeSet(curr_node.fw_aps, next_acl_aps).equals(BDDACLWrapper.bddFalse)) {
                            }
                            continue;
                        }
                        queue.push(new TranverseNode(curr_node.source, next_pt, curr_node.fw_aps, next_acl_aps,
                                curr_node.visited));
                    }
                }
            }
        }
        if (EvalDataplaneVerifier.CHECK_CORRECTNESS) {
            printReach();
        }
    }

    public CFLOBDD updateReach(CFLOBDD origin, HashSet<CFLOBDD> fw_aps, HashSet<CFLOBDD> acl_aps) {
        CFLOBDD sum = mergeSet(fw_aps, acl_aps);

        CFLOBDD temp = CFLOBDD.or(sum, origin);
        sum.deref();
        origin.deref();

        sum = temp;
        return sum;
    }

    // APKeep maintains 2 sets of atoms for forwarding and ACL rules, respectively.
    // Therefore, when the verifier find a loop or a reachable pair, it has to merge
    // those 2 set of atoms to avoid false positive.
    public CFLOBDD mergeSet(HashSet<CFLOBDD> fw_aps, HashSet<CFLOBDD> acl_aps) {
        CFLOBDD sum_fw = BDDACLWrapper.bddFalse.clone();
        for (CFLOBDD ap : fw_aps) {
            CFLOBDD temp = CFLOBDD.or(sum_fw, ap);
            sum_fw.deref();
            sum_fw = temp;
        }

        CFLOBDD sum_acl = BDDACLWrapper.bddFalse.clone();
        for (CFLOBDD ap : acl_aps) {
            CFLOBDD temp = CFLOBDD.and(sum_acl, ap);
            sum_acl.deref();
            sum_acl = temp;
        }

        CFLOBDD sum = CFLOBDD.and(sum_fw, sum_acl);
        sum_fw.deref();
        sum_acl.deref();

        return sum;
    }

    private void printReach() throws IOException {
        FileWriter fw = new FileWriter(
                "network-decision-diagram/results/WAN/reachableBDD",
                false);
        PrintWriter pw = new PrintWriter(fw);
        for (PositionTuple srcNode : reach.keySet()) {
            String src = srcNode.getDeviceName();
            for (PositionTuple dstNode : reach.get(srcNode).keySet()) {
                String dst = dstNode.getDeviceName();
                pw.println(src + " " + dst + " "
                        + reach.get(srcNode).get(dstNode).satCount());
            }
        }
        pw.flush();
    }

    public void Output_Result(String path) throws IOException {
        FileWriter fw = new FileWriter(path, false);
        PrintWriter pw = new PrintWriter(fw);
        for (PositionTuple source : reach.keySet()) {
            for (PositionTuple dest : reach.get(source).keySet()) {
                pw.println(source + " " + dest + " "
                        + reach.get(source).get(dest).satCount() / 4722366482869645213696.0);
                pw.flush();
            }
        }
    }

    public void Output_Result_ACL(String path) throws IOException {
        FileWriter fw = new FileWriter(path, false);
        PrintWriter pw = new PrintWriter(fw);
        for (PositionTuple source : reach.keySet()) {
            for (PositionTuple dest : reach.get(source).keySet()) {
                pw.println(source + " " + dest + " " + reach.get(source).get(dest).satCount());
                pw.flush();
            }
        }
    }


    public void printReachSize() {
        int sum = 0;
        for (PositionTuple src : reach.keySet()) {
            sum += reach.get(src).size();
        }
        System.out.println("reach size:" + sum);
    }
}