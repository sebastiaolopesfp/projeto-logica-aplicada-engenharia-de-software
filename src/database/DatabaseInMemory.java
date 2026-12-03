package database;

import models.BankAccount;
import models.Client;

import java.util.ArrayList;
import java.util.List;
import java.util.Optional;

public class DatabaseInMemory {
    /*@ spec_public @*/ private List<Client> clients;
    /*@ spec_public @*/ private List<BankAccount> bankAccounts;
    /*@ spec_public nullable @*/ private Client clientLogged = null;

    //@ public invariant clients != null;
    //@ public invariant bankAccounts != null;

    //@ public normal_behavior
    //@ ensures clients != null;
    //@ ensures bankAccounts != null;
    //@ ensures clientLogged == null;
    //@ pure
    public DatabaseInMemory() {
        this.clients = new ArrayList<>();
        this.bankAccounts = new ArrayList<>();
    }

    // User methods
    //@ public normal_behavior
    //@ requires client != null;
    //@ assignable clients.*, System.out.outputText;
    public void addClient(Client client) {
        clients.add(client);
        System.out.println("Usuário adicionado: " + client.getName());
    }

    //@ public normal_behavior
    //@ requires cpf != null;
    //@ ensures \result != null;
    //@ pure
    public Optional<Client> findUserByCpf(String cpf) {
        for (Client client : clients) {
            if (client != null && client.getCpf().equals(cpf)) {
                return Optional.of(client);
            }
        }
        return Optional.empty();
    }

    //@ public normal_behavior
    //@ ensures \result != null;
    //@ pure
    public List<Client> listClients() {
        return new ArrayList<>(clients);
    }

    //@ public normal_behavior
    //@ requires account != null;
    //@ assignable bankAccounts.*, System.out.outputText;
    public void addAccount(BankAccount account) {
        bankAccounts.add(account);
        System.out.println("Conta bancária adicionada: " + account.getAccountNumber());
    }

    //@ public normal_behavior
    //@ ensures \result != null;
    //@ pure
    public Optional<BankAccount> findBankAccountByNumber(int bankAccountNumber) {
        for (BankAccount account : bankAccounts) {
            if (account != null) {
                //@ assume \invariant_for(account);
                if (account.getAccountNumber() == bankAccountNumber) {
                    return Optional.of(account);
                }
            }
        }
        return Optional.empty();
    }

    //@ public normal_behavior
    //@ requires cpf != null;
    //@ ensures \result != null;
    //@ pure
    public Optional<BankAccount> listBankAccountByCpf(String cpf) {
        for (BankAccount account : bankAccounts) {
            if (account != null) {
                //@ assume \invariant_for(account);
                if (account.getCpfClient().equals(cpf)) {
                    return Optional.of(account);
                }
            }
        }
        return Optional.empty();
    }

    //@ public normal_behavior
    //@ ensures \result != null;
    //@ pure
    public List<BankAccount> listBankAccount() {
        return new ArrayList<>(bankAccounts);
    }

    //@ public normal_behavior
    //@ ensures \result == clientLogged;
    //@ spec_pure
    public /*@ nullable @*/ Client getClientLogged() {
        return clientLogged;
    }

    //@ public normal_behavior
    //@ assignable this.clientLogged;
    //@ ensures this.clientLogged == clientLogged;
    public void setClientLogged(/*@ nullable @*/ Client clientLogged) {
        this.clientLogged = clientLogged;
    }
}
